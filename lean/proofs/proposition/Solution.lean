import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Insert
import Target

private theorem reverse_positive {n : ℕ} (hn : 0 < n) : 0 < larisReverse n := by
  apply Nat.pos_of_ne_zero
  intro h
  apply Nat.getLast_digit_ne_zero 10 hn.ne'
  apply Nat.digits_zero_of_eq_zero (by decide : (10 : ℕ) ≠ 0) h
  exact List.mem_reverse.mpr (List.getLast_mem _)

private theorem reverse_times_pow (n m : ℕ) (hn : 0 < n) :
    larisReverse (10 ^ m * n) = larisReverse n := by
  unfold larisReverse
  rw [Nat.digits_base_pow_mul (by decide : 1 < 10) hn,
    List.reverse_append, List.reverse_replicate, Nat.ofDigits_append_replicate_zero]

private theorem reverse_involutive {n : ℕ} (hn : 0 < n) (hzero : ¬10 ∣ n) :
    larisReverse (larisReverse n) = n := by
  unfold larisReverse
  rw [Nat.digits_ofDigits 10 (by decide : 1 < 10)]
  · rw [List.reverse_reverse, Nat.ofDigits_digits]
  · intro l hl
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hl)
  · intro h
    have hmod : n % 10 ≠ 0 := fun he => hzero (Nat.dvd_of_mod_eq_zero he)
    simp only [List.getLast_eq_head_reverse, List.reverse_reverse]
    simpa [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn.ne'] using hmod

private theorem count_times_pow (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    larisCount (10 ^ m * n) =
      if 0 ∈ Nat.digits 10 (larisProduct n) then larisCount n else larisCount n + 1 := by
  have hd : larisProduct (10 ^ m * n) = 10 ^ m * larisProduct n := by
    simp only [larisProduct, reverse_times_pow n m hn, Nat.mul_assoc]
  have hsingleton : (List.replicate m (0 : ℕ)).toFinset = {0} := by
    ext x
    simp [hm.ne']
  have hproduct : 0 < larisProduct n := Nat.mul_pos hn (reverse_positive hn)
  unfold larisCount
  rw [hd, Nat.digits_base_pow_mul (by decide : 1 < 10) hproduct,
    List.toFinset_append, hsingleton, Finset.singleton_union]
  by_cases hz : 0 ∈ Nat.digits 10 (larisProduct n)
  · rw [ite_eq_left hz, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hz)]
  · rw [ite_eq_right hz, Finset.card_insert_of_notMem (fun h => hz (List.mem_toFinset.mp h))]

private theorem count_reverse (n : ℕ) (hn : 0 < n) (hzero : ¬10 ∣ n) :
    larisCount n = larisCount (larisReverse n) := by
  unfold larisCount larisProduct
  rw [reverse_involutive hn hzero, Nat.mul_comm n]

private theorem count_powers (m : ℕ) (hm : 0 < m) : larisCount (10 ^ m) = 2 := by
  have hpos : 0 < (1 : ℕ) := by decide
  have hz : 0 ∉ Nat.digits 10 (larisProduct 1) := by decide
  have hc : larisCount 1 = 1 := by decide
  simpa [hz, hc] using count_times_pow 1 m hpos hm

private def witnessSeed (i : Fin 9) : ℕ :=
  ([10, 13, 17, 119, 147, 1069, 1089, 10396, 14979][i.val]?).getD 10

private theorem witness_seed_data :
    ∀ i : Fin 9, 0 < witnessSeed i ∧ larisCount (witnessSeed i) = i.val + 2 ∧
      0 ∈ Nat.digits 10 (larisProduct (witnessSeed i)) := by
  decide +kernel

private theorem pow_above (B : ℕ) : B < 10 ^ (B + 1) := by
  induction B with
  | zero => decide
  | succ B ih =>
    rw [pow_succ]
    omega

private theorem count_unbounded (k : ℕ) (hlo : 2 ≤ k) (hhi : k ≤ 10) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ larisCount n = k := by
  let i : Fin 9 := ⟨k - 2, by omega⟩
  obtain ⟨hpos, hc, hz⟩ := witness_seed_data i
  have hm : 0 < B + 1 := Nat.succ_pos B
  refine ⟨10 ^ (B + 1) * witnessSeed i, ?_, ?_⟩
  · exact (pow_above B).trans_le (Nat.le_mul_of_pos_right _ hpos)
  · rw [count_times_pow _ _ hpos hm, ite_eq_left hz, hc]
    dsimp [i]
    omega

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨count_times_pow, count_reverse, count_powers, ?_, count_unbounded⟩
  have seeds : ∀ n ∈ [13,17,119,147,1069,1089,10396,14979],
      0 < n ∧ 0 ∈ Nat.digits 10 (larisProduct n) := by
    decide +kernel
  intro n hn m hm
  obtain ⟨hp, hz⟩ := seeds n hn
  rw [count_times_pow n m hp hm, ite_eq_left hz]
