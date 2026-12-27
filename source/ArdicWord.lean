import ArdicGeometry
import bridge.GenericTransfer
import AlmanacDefs
import Mathlib.GroupTheory.OrderOfElement

/-! Transfer to arbitrary covering words. The scalar and forest theorems
belong to the upstream library. See README.md for credit and pin. -/

namespace Ardic
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement

variable {m R : ℕ}

def NoRun (m R : ℕ) (hm : 4 ≤ m) : Prop :=
  ∀ (P : OverlapPath (3*m+2+1)) (hp : IsBlockAligned P)
    (s : BlockAlignedLightSegment (by omega : 7 ≤ 3*m+2+1) P hp),
      avoid m R s.deficitString

theorem charge_list (hm : 4 ≤ m) (hr : 0 < R)
    {hk : 7 ≤ 3*m+2+1} {P : OverlapPath (3*m+2+1)} {hp : IsBlockAligned P}
    (s : BlockAlignedLightSegment hk P hp)
    (bar : avoid m R s.deficitString) {xs : List ℕ}
    (real : RealizesChains (3*m+2-2) xs s.deficitString)
    (pos : ∀ x ∈ xs, 1 ≤ x) (ne : xs ≠ []) :
    2 * (xs.sum : ℚ) ≤ 2 * extra m + rate m R * ((xs.length : ℚ) - 1) := by
  have facts := actual_segment_returnAvoidance (by omega : 7 ≤ 3*m+2) s
  have hd : (3*m+2) / 3 = m := by omega
  have hm2 : (3*m+2) % 3 = 2 := by omega
  have size : period (3*m+2) = twoMax m + 1 := by
    simp [period, hm2, hd, twoMax]
    ring
  have elementary : BasicCellAvoidance (3*m+2-2) (twoMax m+1) s.deficitString := by
    rw [← size]
    exact facts.basic
  by_cases hlen : 2 ≤ xs.length
  · have hsucc : TwoSuccessors m xs := by
      apply twoSuccessors_of_avoidance (by omega) real pos
      simpa only [hd, twoThreshold] using facts.residueTwo hm2
    have hb : ∀ x ∈ xs, x ≤ twoMax m := by
      simpa using chain_bound_of_basic (Nat.succ_pos (twoMax m)) real pos elementary hlen
    let cs := greedyChunks (twoThreshold m) xs
    have good := greedy_two_valid m xs hb hsucc
    have e : cs ≠ [] := greedyChunks_ne_nil _ ne
    have flat : ((cs.dropLast ++ [cs.getLast e]).map Chunk.chains).flatten = xs := by
      rw [List.dropLast_concat_getLast]
      exact greedyChunks_flatten _ xs
    have law := of_segment hm hr s real bar flat good.interior
    exact ledger hm hr _ _ law (good.last e) flat
  · have hpos := List.length_pos_iff.mpr ne
    obtain ⟨a, eq⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
    have cap := chain_bound_of_pure real elementary.pure a (by simp [eq])
    have c : (a : ℚ) ≤ (twoMax m : ℚ) + 1 := by exact_mod_cast cap
    rw [eq]
    simp [extra]
    linarith

theorem pack (hm : 4 ≤ m) (hr : 0 < R) (bar : NoRun m R hm) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2+1) (by omega)
      (extra m) (rate m R) := by
  intro P hp s
  change ChainPacking (3*m+2-2) (extra m) (rate m R) s.deficitString
  intro gaps legal pre post occurs
  have H := realizes_chainLengths (by omega : 3 ≤ 3*m+2-2) legal occurs
  have app := charge_list hm hr s (bar P hp s) H
    (chainLengths_positive _ gaps) (chainLengthsFrom_nonempty _ 1 gaps)
  rw [chainLengths_length, chainLengths_sum] at app
  push_cast at app
  simpa only [add_sub_cancel_right, show 3*m+2-2-2 = 3*m-2 by omega] using app

theorem domain (hm : 4 ≤ m) (hr : 0 < R) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+2) (extra m) (rate m R) := by
  have hv : (8 : ℚ) ≤ twoThreshold m := by
    have r := room hm
    exact_mod_cast (by omega : 8 ≤ twoThreshold m)
  have hd := (discount hr).2
  have nonneg : 1 ≤ extra m := by unfold extra; have := Nat.cast_nonneg (α := ℚ) (twoMax m); linarith
  have order : extra m ≤ rate m R := by unfold extra rate; linarith
  have pos : 0 < rate m R := by linarith
  have scale : (10 : ℚ) ≤ ((3*m+2 : ℕ) : ℚ) - 4 := by
    have h14 : (14 : ℚ) ≤ ((3*m+2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 14 ≤ 3*m+2)
    linarith
  refine ⟨by omega, by linarith, order, pos, ?_⟩
  have := mul_le_mul_of_nonneg_left scale pos.le
  linarith

theorem word_of_avoid (hm : 4 ≤ m) (hr : 0 < R) (bar : NoRun m R hm)
    {w : Almanac.Word (3*m+2+1)} (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (extra m) (rate m R) ≤ w.length := by
  refine SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking
    (by omega) ?_ (pack hm hr bar) w ?_
  · simpa only [Nat.add_sub_cancel] using domain hm hr
  · intro perm hl hp
    obtain ⟨a,b,occ⟩ := hw perm hp hl
    exact ⟨a,b,occ.symm⟩

theorem word_of_period (hm : 4 ≤ m) (hr : 0 < R)
    (hR : (forwardMap m hm) ^ R = 1)
    {w : Almanac.Word (3*m+2+1)} (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (extra m) (rate m R) ≤ w.length :=
  word_of_avoid hm hr (fun _ _ s => by_return hm hr hR s) hw

theorem word (hm : 4 ≤ m)
    {w : Almanac.Word (3*m+2+1)} (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (extra m)
      (rate m (orderOf (forwardMap m hm))) ≤ w.length :=
  word_of_period hm (orderOf_pos _) (pow_orderOf_eq_one _) hw

end Ardic
#print axioms Ardic.word
