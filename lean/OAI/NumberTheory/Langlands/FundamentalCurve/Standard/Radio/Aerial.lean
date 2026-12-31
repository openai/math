module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Refine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffView
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.GammaSections
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-!
# Transport criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

open Monitor Forms Via
variable {k l : Type} [Field k] [Field l] [Points k] [Points l]
variable {e : Retag k l} {X : Clock k} {Y : Clock l}

/-- Change of coordinates compatible with transport of harmonics. -/
structure Aerial (q : Link e X Y) (U : Deco.Family X.site) (V : Deco.Family Y.site) where
  reach (A) : (V.dec (q.top.obj A)).O ≃ₗ[ℂ] (U.dec A).O
  small (A x) : (U.dec A).Small (fun n => reach A (x n)) ↔ (V.dec (q.top.obj A)).Small x
  act (A c x) : reach A ((V.dec _).act c x) = (U.dec A).act c (reach A x)
  travel {A B} (f : A.base ⟶ B.base) (h : (V.dec (q.top.obj B)).Hom
      (V.dec (q.top.obj A)) (e.map f).unop) :
    ∃ a : (U.dec B).Hom (U.dec A) f.unop,
      ∀ x, reach A (h.omap x) = a.omap (reach B x)

variable {q : Link e X Y} {U : Deco.Family X.site} {V : Deco.Family Y.site}
  (r : Aerial q U V)
  {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Aerial

abbrev mv (A) := cols (ι := ι) (r.reach A).toLinearMap

omit [DecidableEq ι] in
theorem walk {A B} (f : A.base ⟶ B.base) (h : (V.dec (q.top.obj B)).Hom
      (V.dec (q.top.obj A)) (e.map f).unop) (c : LeafMat A.base.unop ι ι) (x) :
    ∃ a : (U.dec B).Hom (U.dec A) f.unop,
      r.mv A (warp h c x) = warp a c (r.mv B x) := by
  obtain ⟨a,b⟩ := r.travel _ h
  refine ⟨a, PiLp.ext fun i => ?_⟩
  change r.reach A _ = _
  simp_rw [warp.apply,map_sum,r.act,b]
  rfl

variable (W : FrameLaw Y.site ι)

abbrev cable :
    q.top.functor.op ⋙ LineForms V W ⟶ LineForms U (W.view q.top) where
  app A := ModuleCat.ofHom (r.mv _)
  naturality _ _ f := by
    ext x : 2
    change r.mv _ (warp (V.hom (q.top.map f.unop)) _ x) = _
    erw [warp.reroute (congrArg Quiver.Hom.unop (q.top.base_map _))]
    exact (r.walk _ _ _ x).choose_spec
abbrev relay : Lines V W →ₗ[ℂ] Lines U (W.view q.top) :=
  (Γₘ.map (r.cable W)).comp (Γₘ.res q.top.functor)

variable [HaveOmega l]

open Γₘ in
theorem relay_bijective (h : q.Dense) (he : V.Exact) :
    Function.Bijective (r.relay W) := by
  have : IsDenseView q.top := h
  refine (Γₘ.map_bijective (r.cable W) ?_).comp
    ((asSections (P := q.top.functor.op ⋙ LineForms V W)).symm.bijective.comp <|
      (q.top.sections_bijective _ (isSheaf_module_iff.mp
        (LineForms.isSheaf_of_exact V W he))).comp asSections.bijective)
  intro A
  exact ⟨(Function.LeftInverse.injective
    (g := cols (r.reach A).symm.toLinearMap) fun _ =>
      PiLp.ext fun _ => (r.reach A).symm_apply_apply _),
    (Function.RightInverse.surjective
      (g := cols (r.reach A).symm.toLinearMap) fun _ =>
        PiLp.ext fun _ => (r.reach A).apply_symm_apply _)⟩

theorem relay_small (h : q.Dense) (he : V.Exact) (x) :
    Lines.Small (fun n => r.relay W (x n)) ↔ Lines.Small x := by
  have : IsDenseView q.top := h
  refine ⟨fun a => Lines.small_in_view V W q.top he x fun A i =>
    (r.small A _).mp (a A i), fun a A i => ?_⟩
  exact (r.small A _).mpr (a _ i)

include r

/-- Sample transport. -/
theorem transmit (h : q.Dense) (he : V.Exact) (P : FrameLaw Y.floor ι) {c d}
    (s : Sample Y.deck V P c d) :
    Sample X.deck U (P.view q.below) c d := by
  obtain ⟨W,m,a,rfl,rfl⟩ := s
  refine transfer m (LinearEquiv.ofBijective _ (r.relay_bijective W h he))
    (r.relay_small W h he) ?_ ?_
  · rw [← a.forget]
    exact law_ext fun f => congrArg P.trans (q.incl f)
  intro t A B f hf x
  obtain ⟨g,z⟩ := a.pull t _ ((q.tag f).trans hf) x
  change ∃ b : (U.dec B).Hom (U.dec A) (baseMap f).unop,
    r.mv A (look (q.top.obj A) (m t x)) = _
  rw [warp.reroute (congrArg Quiver.Hom.unop (q.base f))] at z
  erw [z]
  exact r.walk ..

end Aerial
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
