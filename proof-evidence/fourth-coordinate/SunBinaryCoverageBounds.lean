import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

namespace SunBinaryCoverage

/-- There are arbitrarily large primes at which the two-square form
`60 * y^2 + z^2` is anisotropic. -/
private theorem exists_inert_prime_gt (B : ℕ) :
    ∃ p > B, p.Prime ∧ jacobiSym (-60) p = -1 := by
  let N := 240 * B.factorial - 1
  have pos := Nat.factorial_pos B
  have hn : N % 240 = 239 := by
    dsimp [N]
    omega
  have ho : Odd N := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-60) N = -1 := by
    rw [jacobiSym.mod_right (-60) ho]
    change jacobiSym (-60) (N % 240) = -1
    rw [hn]
    norm_num
  obtain ⟨p, hp, hdiv, hj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  refine ⟨p, ?_, hp, hj⟩
  by_contra hle
  have hf := Nat.dvd_factorial hp.pos (Nat.le_of_not_gt hle)
  have hd : p ∣ 240 * B.factorial := dvd_mul_of_dvd_right hf 240
  have h1 : p ∣ 1 := by
    apply (Nat.dvd_add_left hdiv).mp
    rwa [show 1 + N = 240 * B.factorial by dsimp [N]; omega]
  exact hp.ne_one (Nat.dvd_one.mp h1)

private theorem excludes_congruence {p : ℕ} (hp : p.Prime) (hj : jacobiSym (-60) p = -1)
    (y z : ℕ) :
    ¬ (60 * y ^ 2 + z ^ 2 ≡ p [MOD p ^ 2]) := by
  intro h
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ 60 * y ^ 2 + z ^ 2 :=
    (h.dvd_iff (dvd_pow_self p (by decide))).mpr (dvd_refl p)
  have hz : (p : ℤ) ∣ (z : ℤ) ^ 2 - (-60) * (y : ℤ) ^ 2 := by
    have key : (z : ℤ) ^ 2 - (-60) * (y : ℤ) ^ 2 = ↑(60 * y ^ 2 + z ^ 2 : ℕ) := by
      push_cast
      ring
    rw [key]
    exact_mod_cast hd
  obtain ⟨hzd, hyd⟩ := jacobiSym.prime_dvd_of_eq_neg_one hj hz
  have hz' : p ∣ z := by exact_mod_cast hzd
  have hy' : p ∣ y := by exact_mod_cast hyd
  have hd' : p ^ 2 ∣ 60 * y ^ 2 + z ^ 2 :=
    dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy' 2) _) (pow_dvd_pow_of_dvd hz' 2)
  have hbad := (h.dvd_iff (dvd_refl (p ^ 2))).mp hd'
  have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos hbad)

private theorem chooseResidue {p : ℕ} (hp : p.Prime) (hp₆₀ : 60 < p) (c : ℕ) :
    ∃ r : ℕ, 60 * r ≡ c + p [MOD p ^ 2] := by
  have hcop : Nat.Coprime 60 (p ^ 2) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hd => (not_le_of_gt hp₆₀) (Nat.le_of_dvd (by decide) hd))).symm
  let u : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 60 hcop
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨r, hr⟩ := ZMod.natCast_zmod_surjective ((↑u⁻¹ : ZMod (p ^ 2)) * ((c + p : ℕ) : ZMod (p ^ 2)))
  refine ⟨r, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [hr, Nat.cast_add]
  change (↑(60 : ℕ) : ZMod (p ^ 2)) * (↑u⁻¹ * (↑c + ↑p)) = ↑c + ↑p
  rw [← ZMod.coe_unitOfCoprime 60 hcop]
  change (u : ZMod (p ^ 2)) * (↑u⁻¹ * (↑c + ↑p)) = ↑c + ↑p
  simp [← mul_assoc]

/-- For any finite set of offsets, a positive-modulus progression
simultaneously excludes every shifted binary quadratic form in the set. -/
theorem excludes_finite_offsets (offsets : List ℕ) :
    ∃ M r : ℕ, 0 < M ∧ ∀ n, n ≡ r [MOD M] → ∀ c ∈ offsets, ∀ y z : ℕ,
      60 * n ≠ c + (60 * y ^ 2 + z ^ 2) := by
  induction offsets with
  | nil => exact ⟨1, 0, by decide, by simp⟩
  | cons c offsets ih =>
    obtain ⟨M, r, hM, hold⟩ := ih
    obtain ⟨p, hpB, hp, hj⟩ := exists_inert_prime_gt (max 60 M)
    have hpM : M < p := lt_of_le_of_lt (Nat.le_max_right ..) hpB
    have hp₆₀ : 60 < p := lt_of_le_of_lt (Nat.le_max_left ..) hpB
    have hc : M.Coprime (p ^ 2) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun hd => (not_le_of_gt hpM) (Nat.le_of_dvd hM hd))).symm
    obtain ⟨s, hs⟩ := chooseResidue hp hp₆₀ c
    obtain ⟨t, htM, htp⟩ := Nat.chineseRemainder hc r s
    refine ⟨M * p ^ 2, t, Nat.mul_pos hM (pow_pos hp.pos _), ?_⟩
    intro n hn d hd y z
    rcases List.mem_cons.mp hd with he | hd
    · subst d
      intro hEq
      have hn' := (hn.of_dvd (dvd_mul_left (p ^ 2) M)).trans htp
      have hmod : c + (60 * y ^ 2 + z ^ 2) ≡ c + p [MOD p ^ 2] :=
        hEq ▸ (hn'.mul_left 60).trans hs
      exact excludes_congruence hp hj y z (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) hmod)
    · exact hold n ((hn.of_dvd (dvd_mul_right M (p ^ 2))).trans htM) d hd y z

/-- Every bound on the fourth-power coordinate excludes an entire progression
of inputs from Sun's two-shift representations. -/
theorem fourth_coordinate_unbounded (B : ℕ) :
    ∃ M r : ℕ, 0 < M ∧ ∀ n, n ≡ r [MOD M] → ∀ x y z w : ℕ,
      x ≤ B → (w = 0 ∨ w = 1) →
      60 * n ≠ 60 * (x ^ 4 + y ^ 2) + z ^ 2 + 11 * 16 ^ w := by
  let offsets := (List.range (B + 1)).flatMap
    (fun x => [60 * x ^ 4 + 11, 60 * x ^ 4 + 176])
  obtain ⟨M, r, hM, h⟩ := excludes_finite_offsets offsets
  refine ⟨M, r, hM, ?_⟩
  intro n hn x y z w hx hw e
  have hm : 60 * x ^ 4 + 11 * 16 ^ w ∈ offsets := by
    apply List.mem_flatMap.mpr
    refine ⟨x, List.mem_range.mpr (by omega), ?_⟩
    rcases hw with rfl | rfl <;> simp
  apply h n hn _ hm y z
  rw [e]
  ring


/-- A concrete progression on which every representation requires `x ≥ 2`. -/
theorem explicit_progression {n x y z w : ℕ} (h : n ≡ 783291916 [MOD 842682841])
    (hx : x ≤ 1) (hw : w = 0 ∨ w = 1) :
    60 * n ≠ 60 * (x ^ 4 + y ^ 2) + z ^ 2 + 11 * 16 ^ w := by
  have avoid {p c : ℕ} (hp : p.Prime) (hj : jacobiSym (-60) p = -1)
      (hd : p ^ 2 ∣ 842682841) (hc : 60 * 783291916 ≡ c + p [MOD p ^ 2]) :
      60 * n ≠ c + (60 * y ^ 2 + z ^ 2) := by
    intro he
    have hmod := ((h.of_dvd hd).mul_left 60).trans hc
    rw [he] at hmod
    exact excludes_congruence hp hj y z (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) hmod)
  have hx' : x = 0 ∨ x = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hw with rfl | rfl
  · intro he
    apply avoid (p := 7) (c := 11) (by decide) (by norm_num) (by decide) (by decide)
    rw [he]
    ring
  · intro he
    apply avoid (p := 11) (c := 176) (by decide) (by norm_num) (by decide) (by decide)
    rw [he]
    ring
  · intro he
    apply avoid (p := 13) (c := 71) (by decide) (by norm_num) (by decide) (by decide)
    rw [he]
    ring
  · intro he
    apply avoid (p := 29) (c := 236) (by decide) (by norm_num) (by decide) (by decide)
    rw [he]
    ring

/-- The first representative of this progression has a witness with `x = 2`. -/
theorem explicit_witness :
    60 * 783291916 = 60 * ((2 : ℕ) ^ 4 + 27757 ^ 2) + 27757 ^ 2 + 11 * 16 ^ 0 := by
  decide

end SunBinaryCoverage
