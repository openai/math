module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Aligned
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Diagram
public import OAI.NumberTheory.Transcendence.Geo.TopSite.LocalSlice
import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic
import OAI.NumberTheory.Transcendence.Geo.QC.Cech
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-! # Sheaf cohomology of a cover cube -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Cube

universe u

private lemma open_qiso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : CxSh.{0,u} (TopSite X)} {B : CxSh.{0,u} (TopSite Y)} [TopSite.LocalSlice.{u,u}]
    (f : A.Arrow B) (h : Topology.IsOpenEmbedding (f.base : Y → X)) (pull : f.IsPull)
    (U : Opens X) (e : ∀ x, x ∈ U ↔ x ∈ Set.range (f.base : Y → X)) :
    ∃ q : A.openCx U ⟶ B.Rsections, q.Qiso ∧ A.topRes U ≫ q = f.rg := by
  let p := Sh.Piece.chart (f := f.base) (U := U) (V := Sh.const _ Unit)
    ⟨fun y _ => ⟨(e _).mpr ⟨y,rfl⟩⟩, fun _ _ _ => TopSite.over_good ..⟩
  refine ⟨f.onCochains p, ?_, rfl⟩

  refine Cx.Hom.qiso_of_bijective _ (TopSite.LocalSlice.onCochains f h.isLocalHomeomorph pull p ⟨?_,?_⟩)
  · rintro ⟨y, _⟩ ⟨z, _⟩ k
    obtain rfl : y = z := h.injective (congrArg Sigma.fst k)
    rfl
  · rintro ⟨x, ⟨hx⟩⟩
    obtain ⟨y,rfl⟩ := (e _).mp hx
    exact ⟨⟨y,()⟩,rfl⟩

variable {S : Scheme.{0}} {J : Type} [SmallCategory J]

abbrev schSites (F : J ⥤ SFT S) :=
  topSites.pre (F ⋙ SFT.forget S ⋙ Scheme.forgetToTop)

variable {ι : Type} [LinearOrder ι] [Fintype ι] [TopSite.LocalSlice.{u,u}]
open Opposite QC.Cech

omit [LinearOrder ι] [Fintype ι] [TopSite.LocalSlice] in
private lemma factors {P Q : (Cube ι)ᵒᵖ ⥤ Cx.{u}}
    (g : ∀ a, Q.obj (op empty) ⟶ P.obj a)
    [∀ a, Epi (g a)] (hg : ∀ {a b} (f : a ⟶ b), g a ≫ P.map f = g b)
    (q : ∀ a, P.obj a ⟶ Q.obj a)
    (eq : ∀ a, g a ≫ q a = Q.map (stop a.unop).op) :
    ∀ a b (f : a ⟶ b), P.map f ≫ q b = q a ≫ Q.map f := by
  intros
  rw [← cancel_epi (g _), ← Category.assoc, hg, eq, ← Category.assoc, eq, ← Q.map_comp]
  rfl

omit [TopSite.LocalSlice] in
private lemma via_factors (P Q : (Cube ι)ᵒᵖ ⥤ Cx.{u})
    (g : ∀ a, Q.obj (op empty) ⟶ P.obj a)
    (surj : ∀ a n, Function.Surjective ((g a).f n))
    (hg : ∀ {a b} (f : a ⟶ b), g a ≫ P.map f = g b)
    (fact : ∀ a, ∃ q : P.obj a ⟶ Q.obj a, q.Qiso ∧ g a ≫ q = Q.map (stop a.unop).op) :
    ((baseCell ι).coh P).Acyclic → ((baseCell ι).coh Q).Acyclic := by
  have epi (a) : Epi (g a) := by
    constructor
    intro Z f h e
    ext n x
    obtain ⟨y,rfl⟩ := surj a n x
    exact congrArg (fun k => k.f n y) e
  choose q hq eq using fact
  let t : P ⟶ Q := ⟨q, factors g hg q eq⟩
  exact ((baseCell ι).qiso_cohTrans (f := t) (fun _ => hq _)).acyclic_iff.mp

lemma Covers.acyclic_rg {F : Cube ι ⥤ SFT S} (cover : Covers F)
    (A : Coeffs.{0,u} (schSites F)) (pull : ∀ a, (A.map (stop a)).IsPull) :
    ((baseCell ι).coh A.Rsections).Acyclic := by
  let C : CxSh (TopSite (F.obj empty).X) := A.obj empty
  have := cover.1
  let U : ι → Opens (F.obj empty).X := fun i => (F.map (stop (one i))).hom.opensRange
  have W : (⨆ i, U i) = ⊤ := eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr (cover.2.2 x)
  exact via_factors (derivedDiagram U C) A.Rsections
    (fun a => C.topRes (inter U a.unop.unop))
    (fun _ => C.res_god_surj _ (by rintro _ ⟨⟩ ⟨⟩ _; rfl))
    (fun _ => C.resOpen_topRes _)
    (fun a => open_qiso (A.map _) (F.map _).hom.isOpenEmbedding (pull _) _
      (fun x => (mem_inter U).trans (cover.2.1 _ x).symm))
    (acyclic_opens U _ W (fun _ _ => C.cart_sup ..) C.vanishes_bot)

/-- For a compatible diagram of cover cubes, augmentation is a
quasi-isomorphism on RΓ. -/
class CoverDescent : Prop where
  qiso {S : Scheme.{0}} {J : Type} [SmallCategory J]
    {ι : Type} [LinearOrder ι] [Fintype ι]
    {F : J × Cube ι ⥤ SFT S}
    (cover : ∀ j, Covers (vertex F j))
    (A : Coeffs.{0,u} (schSites F))
    (pull : ∀ (j : J) (a : Cube ι), (A.map ((Prod.sectR j _).map (stop a))).IsPull)
    (B : Cell J) :
    (Cell.pull A.Rsections (punchAug (𝟭 _) B)).Qiso


theorem CoverDescent.assemblyStep [PunchIso.{0,0,0,0,u}] : CoverDescent.{u} where
  qiso cover A pull B n := PunchIso.bijective (𝟭 _) B A.Rsections n fun i k _ =>
    (acyclic_cell_iff A.Rsections (vertex (𝟭 _) (B.X i))).mpr ((cover (B.X i)).acyclic_rg (A.pre (Prod.sectR (B.X i) _)) (pull _)) k

end OAI.NumberTheory.Transcendence.Cube
