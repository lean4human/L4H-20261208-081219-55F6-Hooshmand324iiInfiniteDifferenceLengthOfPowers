import Target
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.NAry
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Coprime
import Mathlib.Tactic

private theorem zero_mem_positive_iterate {A : Set ℤ} (hA : A.Nonempty) (n : ℕ) :
    0 ∈ hooshmandIteratedDifference A (n + 1) := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, ha, a, ha, sub_self a⟩
  | succ n ih =>
    exact ⟨0, ih, 0, ih, sub_self 0⟩

private theorem positive_iterate_mono {A : Set ℤ} (hA : A.Nonempty) :
    Monotone (fun n : ℕ => hooshmandIteratedDifference A (n + 1)) := by
  apply monotone_nat_of_le_succ
  intro n z hz
  exact ⟨0, zero_mem_positive_iterate hA n, z, hz, sub_zero z⟩

private def differenceUnionSubgroup (A : Set ℤ) (hA : A.Nonempty) : AddSubgroup ℤ :=
  AddSubgroup.ofSub (hooshmandDifferenceUnion A)
    ⟨0, Set.mem_iUnion.mpr ⟨0, zero_mem_positive_iterate hA 0⟩⟩ (by
      intro x hx y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      refine Set.mem_iUnion.mpr ⟨max i j + 1, ?_⟩
      exact ⟨y, positive_iterate_mono hA (le_max_right i j) hj,
        x, positive_iterate_mono hA (le_max_left i j) hi, rfl⟩)

private theorem one_mem_powers (k : ℕ) : 1 ∈ hooshmandFixedBasePowers k :=
  ⟨0, pow_zero (k : ℤ)⟩

private theorem unaugmented_union (k : ℕ) :
    hooshmandDifferenceUnion (hooshmandFixedBasePowers k) =
      (AddSubgroup.zmultiples ((k : ℤ) - 1) : Set ℤ) := by
  let H := differenceUnionSubgroup (hooshmandFixedBasePowers k) ⟨1, one_mem_powers k⟩
  change (H : Set ℤ) = _
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show z ∈ hooshmandDifferenceUnion _ from hz)
    rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
    clear hz
    induction n generalizing z with
    | zero =>
      obtain ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩ := hn
      have hi : (k : ℤ) - 1 ∣ (k : ℤ) ^ i - 1 := by
        simpa using sub_dvd_pow_sub_pow (k : ℤ) 1 i
      have hj : (k : ℤ) - 1 ∣ (k : ℤ) ^ j - 1 := by
        simpa using sub_dvd_pow_sub_pow (k : ℤ) 1 j
      convert dvd_sub hj hi using 1
      ring
    | succ n ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hn
      exact dvd_sub (ih hb) (ih ha)
  · have hk : (k : ℤ) - 1 ∈ H := by
      change (k : ℤ) - 1 ∈ hooshmandDifferenceUnion (hooshmandFixedBasePowers k)
      exact Set.mem_iUnion.mpr
        ⟨0, 1, one_mem_powers k, (k : ℤ), ⟨1, pow_one (k : ℤ)⟩, rfl⟩
    exact AddSubgroup.zmultiples_le.mpr hk

private theorem augmented_union (k : ℕ) :
    hooshmandDifferenceUnion (insert 0 (hooshmandFixedBasePowers k)) = Set.univ := by
  let A := insert 0 (hooshmandFixedBasePowers k)
  have h0 : 0 ∈ A := Set.mem_insert 0 _
  have h1 : 1 ∈ A := Set.mem_insert_of_mem 0 (one_mem_powers k)
  let H := differenceUnionSubgroup A ⟨0, h0⟩
  have hgen : (1 : ℤ) ∈ H := by
    change 1 ∈ hooshmandDifferenceUnion A
    exact Set.mem_iUnion.mpr ⟨0, 0, h0, 1, h1, sub_zero 1⟩
  have htop : ⊤ ≤ H := Int.zmultiples_one ▸ AddSubgroup.zmultiples_le.mpr hgen
  change (H : Set ℤ) = Set.univ
  exact Set.eq_univ_of_forall fun z => htop (AddSubgroup.mem_top z)

-- Both inputs have at most t+1 residues. Take pairwise differences at each level.
private theorem cast_iterate_bound (k t n : ℕ) {A : Set ℤ}
    (hA : A ⊆ insert 0 (hooshmandFixedBasePowers k)) :
    ∃ S : Finset (ZMod (k ^ t)),
      S.card ≤ (t + 1) ^ (2 ^ n) ∧
      ∀ z ∈ hooshmandIteratedDifference A n, (z : ZMod (k ^ t)) ∈ S := by
  classical
  induction n with
  | zero =>
    let P := (Finset.range t).image (fun m => (k : ZMod (k ^ t)) ^ m)
    refine ⟨insert 0 P, ?_, ?_⟩
    · simpa only [pow_zero, pow_one] using
        (Finset.card_insert_le (a := (0 : ZMod (k ^ t))) (s := P)).trans
          (Nat.succ_le_succ ((Finset.card_image_le).trans_eq (Finset.card_range t)))
    · intro z hz
      change z ∈ A at hz
      rcases Set.mem_insert_iff.mp (hA hz) with rfl | ⟨m, rfl⟩
      · simp
      · push_cast
        by_cases hm : m < t
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hm)
          have ht : (k : ZMod (k ^ t)) ^ t = 0 := by
            rw [← Nat.cast_pow, ZMod.natCast_self]
          rw [pow_add, ht, zero_mul]
          exact Finset.mem_insert_self _ _
  | succ n ih =>
    obtain ⟨S, hS, hmem⟩ := ih
    refine ⟨Finset.image₂ (fun a b => b - a) S S, ?_, ?_⟩
    · calc
        _ ≤ S.card * S.card := Finset.card_image₂_le _ _ _
        _ ≤ (t + 1) ^ (2 ^ n) * (t + 1) ^ (2 ^ n) := Nat.mul_le_mul hS hS
        _ = (t + 1) ^ (2 ^ (n + 1)) := by rw [← pow_add, pow_succ, Nat.mul_two]
    · rintro z ⟨a, ha, b, hb, rfl⟩
      rw [Int.cast_sub]
      exact Finset.mem_image₂.mpr ⟨a, hmem a ha, b, hmem b hb, rfl⟩

private theorem exists_large_modulus {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∃ t : ℕ, (t + 1) ^ d < k ^ t := by
  let t := 2 ^ (2 * d + 2)
  have hpos : 0 < t := Nat.two_pow_pos _
  have hlinear : 2 * d + 3 ≤ 2 ^ (d + 2) := by
    rw [pow_succ]
    have hd : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    omega
  have hdegree : (2 * d + 3) * d < t := by
    calc
      _ ≤ 2 ^ (d + 2) * d := Nat.mul_le_mul_right d hlinear
      _ < 2 ^ (d + 2) * 2 ^ d :=
        Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos _)
      _ = t := by rw [← pow_add]; congr 1; omega
  have ht : t + 1 ≤ 2 ^ (2 * d + 3) := by
    change t + 1 ≤ 2 ^ ((2 * d + 2) + 1)
    rw [pow_succ]
    omega
  refine ⟨t, ?_⟩
  calc
    _ ≤ (2 ^ (2 * d + 3)) ^ d := Nat.pow_le_pow_left ht _
    _ = 2 ^ ((2 * d + 3) * d) := (pow_mul _ _ _).symm
    _ < 2 ^ t := pow_lt_pow_right₀ (by decide) hdegree
    _ ≤ k ^ t := Nat.pow_le_pow_left hk _

private theorem multiples_surject_modulus (k t : ℕ) (hk : 2 ≤ k)
    (r : ZMod (k ^ t)) :
    ∃ z : ℤ, z ∈ hooshmandDifferenceUnion (hooshmandFixedBasePowers k) ∧
      (z : ZMod (k ^ t)) = r := by
  have hkone : 1 ≤ k := by omega
  have hcop : Nat.Coprime (k - 1) k := by
    have h : k - 1 ≤ k := Nat.sub_le k 1
    have h' := (Nat.coprime_sub_self_left h).mp
    rw [show k - (k - 1) = 1 by omega] at h'
    exact (h' (Nat.coprime_one_left _)).symm
  let u : (ZMod (k ^ t))ˣ := ZMod.unitOfCoprime (k - 1) (hcop.pow_right t)
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective ((↑u⁻¹ : ZMod (k ^ t)) * r)
  refine ⟨((k : ℤ) - 1) * a, ?_, ?_⟩
  · rw [unaugmented_union, SetLike.mem_coe, Int.mem_zmultiples_iff]
    exact dvd_mul_right _ _
  · have hu : (↑u : ZMod (k ^ t)) = (k : ZMod (k ^ t)) - 1 := by
      rw [ZMod.coe_unitOfCoprime, Nat.cast_sub hkone, Nat.cast_one]
    rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, ← hu, ha, ← mul_assoc]
    simp

private theorem missing_residue (k n : ℕ) (hk : 2 ≤ k) {A : Set ℤ}
    (hA : A ⊆ insert 0 (hooshmandFixedBasePowers k)) :
    ∃ z ∈ hooshmandDifferenceUnion (hooshmandFixedBasePowers k),
      z ∉ hooshmandIteratedDifference A n := by
  obtain ⟨t, ht⟩ := exists_large_modulus hk (2 ^ n)
  obtain ⟨S, hS, hmem⟩ := cast_iterate_bound k t n hA
  have : NeZero (k ^ t) := ⟨pow_ne_zero _ (by omega)⟩
  have hmiss : ∃ r : ZMod (k ^ t), r ∉ S := by
    by_contra! hall
    have huniv : S = Finset.univ := Finset.eq_univ_of_forall hall
    have hcard : S.card = k ^ t := by rw [huniv, Finset.card_univ, ZMod.card]
    omega
  obtain ⟨r, hr⟩ := hmiss
  obtain ⟨z, hz, hzr⟩ := multiples_surject_modulus k t hk r
  exact ⟨z, hz, fun hzn => hr (hzr ▸ hmem z hzn)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  refine ⟨?_, augmented_union k, ?_⟩
  · intro n heq
    obtain ⟨z, hz, hzn⟩ := missing_residue k n hk (Set.subset_insert 0 _)
    exact hzn (heq.symm ▸ hz)
  · intro n heq
    obtain ⟨z, _, hzn⟩ := missing_residue k n hk
      (Set.Subset.rfl : insert 0 (hooshmandFixedBasePowers k) ⊆ _)
    apply hzn
    rw [heq, augmented_union k]
    exact Set.mem_univ z
