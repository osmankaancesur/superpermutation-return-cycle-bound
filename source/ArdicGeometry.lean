import ArdicCredit
import DirectedFragment
import SuperpermutationLowerBound.Refinement.GeometryPacking
import SuperpermutationLowerBound.Refinement.ReflectionTraps
import pairs.ChunkPayment

/-! Use the existing geometric library at commit d02b43b, including its
exact factor and reflected-path hypotheses. The order can be replaced by
any smaller certified obstruction on the same completed pair word. -/

namespace Ardic

open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement

def avoid (m R : ℕ) (d : List ℕ) : Prop :=
  ¬ CellFactor (3*m+2-2) (repeatedCells
    (completedPair (twoMax m - 1) (twoThreshold m - 2)) R) d

def forwardMap (m : ℕ) (hm : 4 ≤ m) : Equiv.Perm (Fin (3*m+2+1)) :=
  let g := cellG (3*m+2) (by omega)
  let h := cellRho (3*m+2) (by omega)
  h * g ^ (twoThreshold m - 2) * h * g ^ (twoMax m - 1)

variable {m R : ℕ} {hk : 7 ≤ 3*m+2+1} {P : OverlapPath (3*m+2+1)}
  {hp : IsBlockAligned P} {ls : List ℕ}

theorem by_return (hm : 4 ≤ m) (hr : 0 < R)
    (period : (forwardMap m hm) ^ R = 1)
    (s : BlockAlignedLightSegment hk P hp) : avoid m R s.deficitString := by
  have h₁ := gap m
  have h₂ := room hm
  exact actual_periodic_pair_avoidance (3*m+2) (by omega) P hp s
    (twoMax m - 1) (twoThreshold m - 2) R (by omega) (by omega) hr period

theorem reverse_pair (hm : 4 ≤ m) (s : BlockAlignedLightSegment hk P hp)
    (real : RealizesChains (3*m+2-2) ls s.deficitString)
    {pre post : List ℕ} {x : ℕ}
    (he : ls = pre ++ [twoThreshold m, x] ++ post) (hx : twoThreshold m < x) :
    False := by
  have hv := room hm
  have rev := actual_cellFactor_reverse_avoidance hk (3*m+2-2)
    (chainWindow (twoThreshold m) (twoThreshold m-1) [])
    (fun _ _ u => residueTwoPair_not_cellFactor m (by omega) (by omega) u) P hp s
  rw [chainWindow_reverse_empty] at rev
  apply rev
  apply real
  exact chainWindow_factor_of_list (middle := []) he (by omega) (by omega)

theorem of_segment (hm : 4 ≤ m) (hr : 0 < R)
    (s : BlockAlignedLightSegment hk P hp)
    (real : RealizesChains (3*m+2-2) ls s.deficitString)
    (bar : avoid m R s.deficitString)
    {cs : List Chunk} {last : Chunk}
    (flat : ((cs ++ [last]).map Chunk.chains).flatten = ls)
    (valid : ∀ c ∈ cs, TwoInterior m c) : Rules m R cs := by
  constructor
  · exact valid
  · intro pre tail he
    by_contra! hbad
    obtain ⟨ys, e⟩ := countA_split m tail
    have spl : cs ++ [last] = pre ++ List.replicate R (A m) ++
        (List.replicate (countA m tail - R) (A m) ++ ys ++ [last]) := by
      conv_lhs => rw [he, e]
      simp only [List.append_assoc]
      rw [← List.append_assoc (List.replicate R _), ← List.replicate_add,
        Nat.add_sub_of_le hbad]
    exact bar (real _ (repeated_pair_factor_of_chunks flat (twoMax m-1)
      (twoThreshold m-2) R hr (by simp) spl))
  · intro pre c tail he enough dangerHead
    cases tail with
    | nil => exact dangerHead
    | cons d ds =>
      cases d with
      | single => exact dangerHead
      | pair x y =>
        change x = twoMax m ∧ m+2 ≤ y at dangerHead
        obtain ⟨rfl, hy⟩ := dangerHead
        obtain ⟨l,hl⟩ : ∃ l, c.chains = l ++ [back c] := by
          cases c with
          | single x => exact ⟨[],rfl⟩
          | pair x y => exact ⟨[x],rfl⟩
        apply actual_directed_chain_triple m (by omega) s real enough hy
          (pre := (pre.map Chunk.chains).flatten ++ l)
          (post := ((ds ++ [last]).map Chunk.chains).flatten)
        rw [← flat, he]
        simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, hl]
        simp [Chunk.chains, List.append_assoc]
  · intro pre tail he
    have diff := gap m
    cases tail with
    | nil => simp [danger, countA]
    | cons c rest =>
      cases c with
      | single x => simp [danger, countA, A]
      | pair x y =>
        have le : x ≤ twoThreshold m := by
          by_contra! hgt
          apply reverse_pair hm s real
            (pre := (pre.map Chunk.chains).flatten)
            (post := y :: ((rest ++ [last]).map Chunk.chains).flatten) _ hgt
          rw [← flat, he]
          simp [Chunk.chains, List.append_assoc]
        have h₁ : x ≠ twoMax m := by omega
        have h₂ : x ≠ twoMax m - 1 := by omega
        simp [danger, countA, A, h₁, h₂]

end Ardic
#print axioms Ardic.of_segment
