import AlmanacDefs
import ArdicWord

namespace AlmanacSubmission

/-- A return-order lower bound for all alphabet sizes 3m+3, m at least four. -/
theorem uniform_return_lower :
    ∀ {m : Nat} (hm : 4 ≤ m) {w : Almanac.Word (3*m+2+1)},
      Almanac.IsSuperpermutation (3*m+2+1) w →
      SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (Ardic.extra m)
        (Ardic.rate m (orderOf (Ardic.forwardMap m hm))) ≤ w.length := Ardic.word

end AlmanacSubmission
