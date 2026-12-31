module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slider
public import OAI.NumberTheory.Langlands.ULPlan.TotalJump
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber

/-! # Slider comparison for viewers across revisions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory PIT ULPlan Filter
open scoped Ac

def jumpIso {C : Ac} {x y : C} (e : IsoA x y) : x ≅ y :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

theorem ArrowEq.jump {C : Ac} {x y x' y' : C} {f : Mor x y} {g : Mor x' y'}
    (e : ArrowEq f g) :
    f ≫ₐ jump y y' = jump x x' ≫ₐ g := by
  cases e
  simp

namespace PIT.Slider

variable [Serre.Available.{0}] {I D E ι κ T : Type} [AddCommGroup D] [AddCommGroup E]
    [SmallCategory T] {M : Machine I} {R : M.Revision}
    {B : Playbill M D ι} {C : Playbill (M.revise R) E κ} {φ : D →+ E}
    {f : B.seeds.Map C.seeds} {a : Abacus M D T} {b : Abacus (M.revise R) E T}
    (s : Slider B C φ f a b) (h : a.Loaded B (.id _)) (v : Viewer M)

include s h

omit [Serre.Available] in
theorem view_ae (x t) :
    ∀ᶠ i in B.edict.st.U.f,
      (v.revise R).obj (b.plate C (f.obj x) t).box i = v.obj (a.plate B x t).box i :=
  let q := congrArg Sheet.box (s.plate x t)
  (v.twin_obj s.covers (h.marked x t).toClear.holds q).mono fun _ => Eq.symm


/-- Definitional use: the stations have the displayed viewer readers with
common ultrafilter. No switch-coherence or lease assumptions. -/
def view (l : ∀ w d, B.edict.head.live w d → C.edict.head.live w (φ d)) :
    ((b.roll {C with reader := (v.revise R).reader B.edict.st.U}).pre f).Match
      (a.roll {B with reader := v.reader B.edict.st.U}) where
  live := s.live l
  iso x t _ := jumpIso (rankedJump (s.view_ae h v x t))
  test x _ _ k _ _ := rankedJump_square (s.view_ae h v _ _) (s.view_ae h v _ _) <|
    ((s.nav h x k).viewer s.covers v).mono fun _ e => e.symm.jump
  edge d t _ _ := rankedJump_square (s.view_ae h v _ _) (s.view_ae h v _ _) <|
    ((s.stroke h d t).viewer s.covers v).mono fun _ e => e.symm.jump

end PIT.Slider

end OAI.NumberTheory.Langlands.LatticeModifications
