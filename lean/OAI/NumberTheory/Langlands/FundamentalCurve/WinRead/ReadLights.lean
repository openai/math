module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.SplitLattice

/-!
# Exactness criterion

If specialization loses no pairwise distances on a wire subsystem,
it respects all PP operations there. Besides rank identities, use
lattice expression reduction (split injections).
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Combinatorics.Langlands
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {p : WinRead S} {d : ℝ} {X : C}

public theorem Good.exact_pair (h : p.Good d) {x y : S.pred X}
    (e : dist (p.sp x) (p.sp y) = max d 0 * dist x y) :
    p.sp (x ⊔ y) = p.sp x ⊔ p.sp y ∧ p.sp (x ⊓ y) = p.sp x ⊓ p.sp y := by
  change rdist _ _ = _ * rdist _ _ at e
  rw [rdist_eq, rdist_eq, mul_sub, ← h.rk_sp, ← h.rk_sp] at e
  have a : p.sp x ⊔ p.sp y ≤ p.sp (x ⊔ y) := h.obs.le_sp_sup ..
  have b : p.sp (x ⊓ y) ≤ p.sp x ⊓ p.sp y := h.obs.sp_inf_le ..
  exact ⟨(eq_of_le_of_rk_ge a (by linarith only [e, rk_mono b])).symm,
    eq_of_le_of_rk_ge b (by linarith only [e, rk_mono a])⟩

variable (h : p.Good d) {H : S.Sub}
  (n : ∀ {X} {x y : S.pred X}, H.mem x → H.mem y →
      dist (p.sp x) (p.sp y) = max d 0 * dist x y)

include h n

private theorem term_exact (t : PPTerm H.sys.pred X) :
    p.sp (t.eval (fun i => H.incl i)) = t.eval (fun i => p.sp (H.incl i)) := by
  have sp {X Y} (i : PPSplit X Y) (x : S.pred X) :
      p.sp (S.map i.f x) = p.map i.f (p.sp x) :=
    h.obs.sp_map_of_split i.f i.r i.eq x
  obtain ⟨Y, i, e, eq⟩ := t.exists_tiles
  apply Function.LeftInverse.injective (i.pre_map p.toPP)
  rw [← sp, ← eq, ← eq]
  suffices ∀ e : LatExpr (PPTerm.Tile H.sys.pred Y),
      H.mem (e.eval (PPTerm.Tile.atVar fun j => H.incl j)) ∧
      p.sp (e.eval (PPTerm.Tile.atVar fun j => H.incl j)) =
        e.eval (PPTerm.Tile.atVar fun j => p.sp (H.incl j)) from (this e).2
  intro e
  induction e with
  | leaf k =>
    cases k with
    | bot => exact ⟨H.bot, h.sp_bot⟩
    | top i =>
      exact ⟨H.map _ H.top, (sp i ⊤).trans (congrArg _ h.sp_top)⟩
    | var i x => exact ⟨H.map _ x.property, sp i _⟩
  | sup _ _ a b =>
    exact ⟨H.sup a.1 b.1, (h.exact_pair (n a.1 b.1)).1.trans (congrArg₂ _ a.2 b.2)⟩
  | inf _ _ a b =>
    exact ⟨H.inf a.1 b.1, (h.exact_pair (n a.1 b.1)).2.trans (congrArg₂ _ a.2 b.2)⟩

public theorem Good.lights : p.Lights H where
  sp_sup hx hy := (h.exact_pair (n hx hy)).1
  sp_inf hx hy := (h.exact_pair (n hx hy)).2
  sp_map f _ hx := term_exact h n (.map f (.var ⟨_, hx⟩))
  sp_pre f _ hy := term_exact h n (.pre f (.var ⟨_, hy⟩))

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
