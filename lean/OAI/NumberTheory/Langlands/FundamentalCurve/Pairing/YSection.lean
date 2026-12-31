module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plays

/-! Comparison of sections by pullback along Y → C. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {K : Kit k} {m : Metering K}

theorem Marking.RecoversBy.eq {d : Deco K.unaryChart}
    {g} (h : (m.marking _).RecoversBy d g) {s : d.O} {v}
    (w : (K.full _).Engraves m v s) :
    s = g (v 0) := by
  obtain ⟨x,⟨p,hp,lim⟩,⟨I,hI⟩,rfl⟩ := w
  refine h.realize x ⟨⟨I,fun j _ f f' a => hI f f' a j⟩, ?_⟩
  refine (((PiLp.continuous_apply 2 _ 0).tendsto _).comp lim).congr (fun j => ?_)
  change (m.marking _).put ((p j).1 0) = _
  rw [← hp]
  congr 1
  change _ = Phi.map (𝟙 _) (K.total _ _)
  simp [Kit.total_apply]


private theorem row_invariant {D E : Display k} (U : Deco.Family D) (i : DisplayMap E D)
    (x : Γₘ (i.functor.op ⋙ U.O)) {X : E.Test}
    (f : X ⟶ X) {g} (e : (baseMap f).unop = g)
    (h : (U.dec (i.obj X)).Hom (U.dec (i.obj X)) g) :
    h.omap (x.app X) = x.app X := by
  replace e : (baseMap (i.map f)).unop = g := by rw [DisplayMap.base_map,e]
  subst g
  exact x.natural f

omit [Points k] in
theorem quot_obj_surjective {Z : Type} [Group Z] (F : Frame k Z) (c) :
    Function.Surjective (F.quot c).obj :=
  fun X => ⟨F.point false (F.under X) (F.label X), rfl⟩

private theorem ext {R : Type} [Ring R] {D : Type*} [Category* D]
    {P : Dᵒᵖ ⥤ ModuleCat R} {X : D} (f : ∀ Y, Y ⟶ X)
    {a b : Γₘ P} (e : a.app X = b.app X) : a = b := by
  ext Y : 1
  rw [← a.natural (f Y), ← b.natural (f Y), e]

namespace CurvePlays
variable [ContinuousConstSMul K.G.Z K.G.Pt] {o : K.G.Retained}

theorem forms_board (h : CurvePlays m o) (v) :
    ((m.cLeaf o).forms v).app (K.g.board true true _) =
      (m.marking _).gamma ((K.g.cSetup true K.s o).dec (K.g.board true true _)) (v 0) :=
  (h.curve.authorized true).recovers.eq (h.curveBook.verse.engraves v)

theorem sections (h : CurvePlays m o) :
    Function.Bijective
      (Γₘ.res (F := (K.g.cSetup true K.s o).family.O)
        ((K.g.curve true).quot _).functor) := by
  let X := K.g.board true false (Context.free K.G.Z 1)
  constructor
  · intro a b e
    exact ext K.g.hit (congrArg (Γₘ.eval X) e)
  intro x
  have hx : K.Fixed ((K.g.cSetup true K.s o).dec (K.g.board true true _)) (x.app X) :=
    fun p hp => row_invariant _ _ x (K.g.boardRow p)
      (congrArg CommAlgCat.ofHom (K.g.coeff_boardRow _)) hp
  obtain ⟨v,hv⟩ := (h.curve.authorized true).recovers.lift hx
  use (m.cLeaf o).forms (WithLp.toLp 2 (fun _ => v))
  apply ext K.g.hit
  rw [Γₘ.res_app]
  exact (h.forms_board _).trans hv

end CurvePlays
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
