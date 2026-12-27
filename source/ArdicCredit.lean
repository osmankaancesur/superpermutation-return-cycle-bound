import pairs.TwoClassification
import Mathlib.Tactic

/-! The suffix charge in proof/08-pair-return.md. Uses the Chunk type and
local inequalities of the pinned upstream library. No concrete alphabet size
or numerical return table occurs in this file. -/

namespace Ardic
open ChainReturns
noncomputable section
open Classical

def A (m : ℕ) : Chunk := .pair (twoMax m - 1) (twoThreshold m - 2)

def back : Chunk → ℕ
  | .single x => x
  | .pair _ y => y

def danger (m : ℕ) : List Chunk → Prop
  | .pair x y :: _ => x = twoMax m ∧ m + 2 ≤ y
  | _ => False

def countA (m : ℕ) : List Chunk → ℕ
  | [] => 0
  | c :: cs => if c = A m then countA m cs + 1 else 0

theorem countA_split (m : ℕ) (xs : List Chunk) :
    ∃ ys, xs = List.replicate (countA m xs) (A m) ++ ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    by_cases h : c = A m
    · obtain ⟨ys, hy⟩ := ih
      refine ⟨ys, ?_⟩
      rw [countA, ite_eq_left h, List.replicate_succ, List.cons_append, h]
      exact congrArg (List.cons _) hy
    · exact ⟨c :: cs, by simp [countA, h]⟩

/-- Conditions on interior tiles only. The three nonlocal conditions are
taken from completed pairs, the directed triple and the reflected pair. -/
structure Rules (m R : ℕ) (xs : List Chunk) : Prop where
  valid : ∀ c ∈ xs, TwoInterior m c
  short : ∀ pre tail, xs = pre ++ tail → countA m tail < R
  block : ∀ pre c tail, xs = pre ++ c :: tail → m + 2 ≤ back c → ¬ danger m tail
  reflect : ∀ pre tail, xs = pre ++ .single (twoThreshold m) :: tail →
    ¬ danger m tail ∧ countA m tail = 0

theorem Rules.tail {m R c cs} (h : Rules m R (c :: cs)) : Rules m R cs := by
  refine ⟨fun x hx => h.valid x (List.mem_cons_of_mem _ hx), ?_, ?_, ?_⟩
  · intro pre ys he
    exact h.short (c :: pre) ys (by simp [he])
  · intro pre x ys he
    exact h.block (c :: pre) x ys (by simp [he])
  · intro pre ys he
    exact h.reflect (c :: pre) ys (by simp [he])

def disc (R : ℕ) : ℚ := 1 / (R : ℚ)
def rate (m R : ℕ) : ℚ := (twoMax m : ℚ) + twoThreshold m - 3 - disc R
def extra (m : ℕ) : ℚ := (twoMax m : ℚ) + 2

def gain (m R : ℕ) (c : Chunk) : ℚ :=
  2 * c.tile.chainLength - rate m R * c.tile.chains

def price (m R : ℕ) (xs : List Chunk) : ℚ :=
  if danger m xs then 4 else 2 * (countA m xs : ℚ) * disc R

variable {m R : ℕ}

theorem gap (m : ℕ) : twoMax m = twoThreshold m + m := by
  unfold twoMax twoThreshold
  ring

theorem room (hm : 4 ≤ m) : 2*m + 8 ≤ twoThreshold m := by
  unfold twoThreshold
  nlinarith

theorem discount (hr : 0 < R) : 0 < disc R ∧ disc R ≤ 1 := by
  have h : (1 : ℚ) ≤ R := by exact_mod_cast hr
  unfold disc
  exact ⟨by positivity, (div_le_iff₀ (by linarith : (0 : ℚ) < R)).mpr (by linarith)⟩

theorem price_low {cs} (hr : 0 < R) (h : Rules m R cs) (hnd : ¬ danger m cs) :
    price m R cs ≤ 2 - 2 * disc R := by
  have H : countA m cs + 1 ≤ R := h.short [] cs rfl
  have H' : (countA m cs : ℚ) + 1 ≤ R := by exact_mod_cast H
  have hR : (0 : ℚ) < R := by exact_mod_cast hr
  have mul := mul_le_mul_of_nonneg_right H' (discount hr).1.le
  have iden : (R : ℚ) * disc R = 1 := by
    unfold disc
    field_simp
  rw [price, ite_eq_right hnd]
  linarith

theorem price_range {cs} (hr : 0 < R) (h : Rules m R cs) :
    0 ≤ price m R cs ∧ price m R cs ≤ 4 := by
  by_cases hd : danger m cs
  · simp [price, hd]
  · have hl := price_low hr h hd
    have hp := (discount hr).1
    exact ⟨by rw [price, ite_eq_right hd]; positivity, by linarith⟩

theorem gain_one (m R x : ℕ) :
    gain m R (.single x) =
      2 * (x : ℚ) - twoMax m - twoThreshold m + 3 + disc R := by
  simp [gain, Chunk.tile, rate]
  ring

theorem gain_two (m R x y : ℕ) :
    gain m R (.pair x y) =
      2 * ((x : ℚ) + y - twoMax m - twoThreshold m + 3 + disc R) := by
  simp [gain, Chunk.tile, rate]
  ring

theorem step {c cs} (hm : 4 ≤ m) (hr : 0 < R) (h : Rules m R (c :: cs)) :
    gain m R c + price m R cs ≤ price m R (c :: cs) := by
  have base := h.valid c (by simp)
  have low := (price_range hr h).1
  have hi := (price_range hr h.tail).2
  have hd := (discount hr).2
  have hgap := gap m
  have hv := room hm
  by_cases tiny : back c < m+2
  · suffices hg : gain m R c ≤ -4 by linarith
    cases c with
    | single x =>
      simp only [back] at tiny
      have hsmall : 2*(x : ℚ) + 8 ≤ (twoMax m : ℚ) + twoThreshold m :=
        by exact_mod_cast (by omega : 2*x+8 ≤ twoMax m + twoThreshold m)
      rw [gain_one]
      linarith
    | pair x y =>
      simp only [back] at tiny
      simp only [TwoInterior] at base
      have hsmall : (x : ℚ) + y + 6 ≤ (twoMax m : ℚ) + twoThreshold m :=
        by exact_mod_cast (by omega : x+y+6 ≤ twoMax m + twoThreshold m)
      rw [gain_two]
      linarith
  have nd := h.block [] c cs rfl (by omega)
  have upper := price_low hr h.tail nd
  cases c with
  | single x =>
    simp only [TwoInterior] at base
    by_cases top : x = twoThreshold m
    · subst x
      have hx := (h.reflect [] cs rfl).2
      have hp : price m R cs = 0 := by simp [price, nd, hx]
      have d : (twoThreshold m : ℚ) + 4 ≤ twoMax m :=
        by exact_mod_cast (by omega : twoThreshold m + 4 ≤ twoMax m)
      rw [gain_one]
      linarith
    · have d : 2*(x : ℚ) + 6 ≤ (twoMax m : ℚ) + twoThreshold m :=
        by exact_mod_cast (by omega : 2*x+6 ≤ twoMax m + twoThreshold m)
      rw [gain_one]
      linarith
  | pair x y =>
    simp only [back] at tiny
    simp only [TwoInterior] at base
    rcases base with ⟨hx,hx',hy,hxy⟩
    rw [gain_two]
    by_cases top : x = twoMax m
    · have dang : danger m (.pair x y :: cs) := ⟨top, by omega⟩
      have d : (x : ℚ) + y + 2 ≤ (twoMax m : ℚ) + twoThreshold m :=
        by exact_mod_cast (by omega : x+y+2 ≤ twoMax m + twoThreshold m)
      have full : price m R (.pair x y :: cs) = 4 := by rw [price, ite_eq_left dang]
      rw [full]
      linarith
    by_cases crit : Chunk.pair x y = A m
    · have eq : (x : ℚ) + y + 3 = (twoMax m : ℚ) + twoThreshold m := by
        have he : x = twoMax m - 1 ∧ y = twoThreshold m - 2 := by
          simpa [A] using crit
        exact_mod_cast (by omega : x+y+3 = twoMax m + twoThreshold m)
      have notDang : ¬ danger m (.pair x y :: cs) := fun hdg => top hdg.1
      simp only [price, ite_eq_right nd, ite_eq_right notDang, countA, ite_eq_left crit,
        Nat.cast_add, Nat.cast_one]
      linarith
    · have notBoth : ¬(x = twoMax m - 1 ∧ y = twoThreshold m - 2) := by
        simpa [A] using crit
      have d : (x : ℚ) + y + 4 ≤ (twoMax m : ℚ) + twoThreshold m :=
        by exact_mod_cast (by omega : x+y+4 ≤ twoMax m + twoThreshold m)
      linarith

theorem interior (hm : 4 ≤ m) (hr : 0 < R) (cs : List Chunk) (h : Rules m R cs) :
    (cs.map (gain m R)).sum ≤ price m R cs := by
  induction cs with
  | nil => simp [price, danger, countA]
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons]
    exact (add_le_add_right (ih h.tail) _).trans (step hm hr h)

theorem terminal (hm : 4 ≤ m) (hr : 0 < R) {c} (h : TwoFinal m c) :
    4 + gain m R c ≤ 2 * extra m - rate m R := by
  have hd := (discount hr).2
  have hv := room hm
  have hgap := gap m
  unfold extra rate
  cases c with
  | single x =>
    have hx : (x : ℚ) ≤ twoMax m := by exact_mod_cast (show x ≤ twoMax m from h)
    rw [gain_one]
    linarith
  | pair x y =>
    simp only [TwoFinal] at h
    have hy : 2*((x : ℚ) + y) + 5 ≤ 3 * (twoMax m : ℚ) + twoThreshold m :=
      by exact_mod_cast (by omega : 2*(x+y) + 5 ≤ 3 * twoMax m + twoThreshold m)
    rw [gain_two]
    linarith

theorem gain_eq (m R : ℕ) (cs : List Chunk) :
    (cs.map (gain m R)).sum =
      2 * (((cs.map Chunk.chains).flatten).sum : ℚ) -
      rate m R * (((cs.map Chunk.chains).flatten).length : ℚ) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases c <;> simp [gain, Chunk.tile, Chunk.chains] <;> ring

theorem ledger (hm : 4 ≤ m) (hr : 0 < R) (cs : List Chunk) (last : Chunk)
    (hi : Rules m R cs) (hf : TwoFinal m last)
    {ls : List ℕ} (he : ((cs ++ [last]).map Chunk.chains).flatten = ls) :
    2 * (ls.sum : ℚ) ≤ 2 * extra m + rate m R * ((ls.length : ℚ) - 1) := by
  have h₁ := (interior hm hr cs hi).trans (price_range hr hi).2
  have h₂ := terminal hm hr hf
  have facts := gain_eq m R (cs ++ [last])
  rw [he, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at facts
  linarith

end
end Ardic
#print axioms Ardic.ledger
