module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Table

/-!
# Capturing a tick
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide
variable {n : ℕ} {R : ℝ} {p q : Price n}
variable {i : Fin n} {l : ℝ}
variable {φ : Degree L} {see : Rule m E → L} {r : ℝ}

variable {F : Table T n} {G : FlagChain L n}
variable {s : ℝ}

lemma box.shift_one (h : Box (R-1) p) (hs : |s| ≤ 1) :
    Box R (shift p s) := by
  have pR : 0 ≤ R := (norm_nonneg _).trans (h.2.trans (by linarith))
  refine ⟨fun i j e => add_le_add (h.1 e) le_rfl,
    (pi_norm_le_iff_of_nonneg pR).mpr (fun i => ?_)⟩
  exact (norm_add_le _ _).trans ((add_le_add ((norm_le_pi_norm p i).trans h.2) hs).trans (by linarith))

variable (V) in
/-- Sale with carrier ticket, subsidy s, fees J; plus l at c. -/
def strike (X : M.Sq m.A.pos) (z) (s : ℝ)
    (ticket : ℝ≥0) (T : Rule m E) (J : CutTilt (Rule m E)) (l : ℝ≥0) (c : Rule m E) :=
  V.price X z s ((ticket,T)::(l,c)::J)

namespace Table
def common (F : Table T n) (R : ℝ) (p : Price n) (i : Fin n) (l : ℝ) :=
  pulses F.cut (shared p i l) (R-1)

variable (V) in
/-- Strike at c. -/
def hit (F : Table T n) (X : M.Sq m.A.pos) (z) (k R : ℝ)
    (p : Price n) (i : Fin n) (l s : ℝ) :=
  strike V X z (R-1-s) (ticket k R) T (F.common R p i l) l.toNNReal
end Table

variable (ck : Click (R-1) p q i l) (pr : 0 ≤ R)
include pr

namespace Venue
variable (a : Venue V X z T k total φ see r) (h : F.Shows see G)
include a h

lemma hit (hs : |s| ≤ 1) {c} (hc : Inside T c) :
    F.hit V X z k R p i l s c * r =
      hm φ (R-1-s) (tick G.cut p i l (R-1) (see c)) := by
  have ht : k + max (R-1-s) 0 ≤ ticket k R :=
    (add_le_add le_rfl (max_le (by linarith [(abs_le.mp hs).1]) pr)).trans
      (Real.le_coe_toNNReal _)
  change V.price X z _ ((ticket k R,T)::tick F.cut p i l (R-1) c) * _ = _
  rw [a.price _ ht, tick_map, show see ∘ F.cut = G.cut from funext h.cut]
  exact (CutTilt.uses_cons ..).mpr ⟨hc,pulses_uses _ _ F.inside⟩

include ck

lemma hit_value (c : F.Cell i) (u) (hu : φ u ≠ ⊥) :
    (φ u).toReal - G.charge p u + l * bonus G (h.cell c) u ≤
      F.hit V X z k R p i l 0 c.rule * r := by
  rw [a.hit pr h (by simp) c.inside,sub_zero]
  exact ck.mark_price G φ (h.cell c) u hu

end Venue

include ck

lemma Staged.respond (st : Staged V X z T k total) (hs : |s| ≤ 1) (F : Table T n) :
    F.visit V X z k R (shift p s) = F.hit V X z k R p i l s (F.cut i.castSucc) ∧
    F.visit V X z k R (shift q s) = F.hit V X z k R p i l s (F.cut i.succ) := by
  obtain ⟨_,_,_,_,φ,_,_,a⟩ := st
  obtain ⟨G,h⟩ := a.shows F
  rw [← mul_left_inj' a.pos.ne', a.visit h pr (box.shift_one ck.before hs), a.hit pr h hs (F.inside _), h.cut]
  refine ⟨(ck.ticking G φ s).1,?_⟩
  rw [← mul_left_inj' a.pos.ne', a.visit h pr (box.shift_one ck.after hs), a.hit pr h hs (F.inside _), h.cut]
  exact (ck.ticking G φ s).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
