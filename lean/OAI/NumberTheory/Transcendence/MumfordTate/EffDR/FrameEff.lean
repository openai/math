module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Setup
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.EffPunch
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API
import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.EnumCats
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Effective quantification of the diagram data in a certificate -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.IntegralSearch
open Effective
open Cube

section

variable {I J : Type} [SmallCategory I] [SmallCategory J]

class Display (F : Frame I) where
  u (i) : AGFrame (F.U.obj i)
  b (i) : AGFrame (F.B.obj i)
  m (i) : AGFrame (F.M.obj i)

attribute [implicit_reducible, instance] Display.u Display.b Display.m

instance (F : Frame I) [Display F] (t : J ⥤ I) : Display (F.pre t) where
  u i := Display.u (F := F) (t.obj i)
  b i := Display.b (F := F) (t.obj i)
  m i := Display.m (F := F) (t.obj i)

instance (U B M j m a o sn) [h : ∀ i, AGFrame (Functor.obj U i)]
    [k : ∀ i, AGFrame (Functor.obj B i)] [l : ∀ i, AGFrame (Functor.obj M i)] :
    Display (@Frame.mk I _ U B M j m a o sn) := ⟨h,k,l⟩

def frameData [ERep I] [∀ i j : I, ERep (i ⟶ j)]
    (F : Frame I) [Display F] : ETask :=
  diagramData F.U ∧ₑ diagramData F.B ∧ₑ diagramData F.M ∧ₑ getE F.j ∧ₑ getE F.m

end

scoped macro "ECFRAME " I:term:max ppSpace F:ident ", " t:term : term =>
  `(ALL ($F:ident : Frame $I) [Display $F], frameData $F ⟶ₑ $t)

@[effect] lemma eff_gen : Eff gen := by
  unfold gen
  eff

lemma eff_frame_mk :
    Can (ECAT I, EDIAG I ℚ U B, EDIAG I ℤ M,
      INPUT j m, ALL a o sn,
      frameData (@Frame.mk I _ U B M j m a o sn)) := by
  eff_intro' I U B M j m a o sn
  eff_change diagramData U ∧ₑ diagramData B ∧ₑ diagramData M ∧ₑ getE j ∧ₑ getE m
  eff

lemma eff_frame_pre [AG] :
    Can (ECAT I J, ECFRAME I F, INPUT t : J ⥤ I, frameData (F.pre t)) := by
  eff_intro' I J F t
  unfold Frame.pre
  eff_apply eff_frame_mk
  all_goals eff

attribute [effect] eff_frame_mk eff_frame_pre

@[effect] lemma eff_toCenter [AG] :
    Can (ECAT J, EFIN ι, getE (Frame.toCenter J ι)) := by
  unfold Frame.toCenter
  eff

@[effect] lemma eff_frame_center [AG] :
    Can (ECAT J, EFIN ι, ECFRAME (J × Cube ι) F, frameData F.center) := by
  unfold Frame.center
  eff

private lemma covers_test {S : Scheme.{0}} {ι : Type} (X : Cube ι ⥤ SFT S) :
    Covers X ↔
      (∀ a, IsOpenImmersion (X.map (stop a)).hom) ∧
      (∀ a, Set.range (X.map (stop a)).hom = ⋂ i : ↥(a.unop), Set.range (leg X i.val).hom) ∧
      (⋃ i, Set.range (leg X i).hom) = Set.univ := by
  simp [Covers, Set.ext_iff, Subtype.forall]

@[effect] lemma semi_covers [AG] :
    Can (ERING R, EFIN ι, EDIAG (Cube ι) R X, semi (Covers X)) := by
  eff_intro' R ι X +_
  rw [covers_test]
  unfold leg
  eff

private lemma label_test {U B : SchFT ℚ} (j : U ⟶ B) :
    Nonempty (Labels j) ↔
      ∃ (n : ℕ) (D : Fin n → B.X.IdealSheafData), B.π.SNC D ∧
        Set.range j.hom = ⋂ i, (↑(D i).support : Set B.X)ᶜ := by
  simp only [Set.ext_iff, Set.mem_iInter, Set.mem_compl_iff]
  exact ⟨fun ⟨l⟩ => ⟨_,_,l.snc,l.range⟩, fun ⟨_,_,h,k⟩ => ⟨⟨_,_,h,k⟩⟩⟩

@[effect] lemma semi_label [AG] :
    Can (ESCH ℚ U B, INPUT j : U ⟶ B, semi (Nonempty (Labels j))) := by
  eff_intro' U B j
  rw [label_test]
  eff

lemma semi_exists_frame [AG] :
    Can (ECAT I, ALL p : Frame I → Prop,
      (ECFRAME I F, semi (p F)) ⟶ₑ semi (∃ F, p F)) := by
  eff_intro' I p +b
  rw [show (∃ F, p F) ↔ (∃ U B M j m a o sn, p (@Frame.mk I _ U B M j m a o sn)) from
    ⟨fun ⟨F,h⟩ => ⟨_,_,_,_,F.m,F.affine,F.openImm,F.sn,h⟩,
      fun ⟨_,_,_,_,_,_,_,_,h⟩ => ⟨_,h⟩⟩]
  eff [SemiCat.exists_diagram]

@[effect] lemma semi_projective [AG] :
    Can (ECAT I, ECFRAME I F, semi F.projective) := by
  unfold Frame.projective
  eff

private lemma cech_test {J : Type} [SmallCategory J] {ι : Type}
    (F : Frame (J × Cube ι)) :
    F.Cech ↔
      F.center.projective ∧ (∀ j, Covers (vertex F.M j)) ∧
      (∀ j, Covers (vertex F.B j)) ∧ (∀ j, Covers (vertex F.U j)) ∧
      (∀ j a, IsPullback (F.j.app (j,a)).hom
        (F.U.map (Prod.mkHom (𝟙 j) (stop a))).hom
        (F.B.map (Prod.mkHom (𝟙 j) (stop a))).hom
        (F.j.app (j,empty)).hom) :=
  ⟨fun h => ⟨h.projective,h.M,h.B,h.U,h.restrict⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

private lemma semi_vertex_covers [AG] :
    Can (ECAT J, EFIN ι, ERING R, EDIAG (J × Cube ι) R X,
      INPUT j, semi (Covers (vertex X j))) := by
  eff_intro' J ι R X j
  let : ∀ a, AGFrame ((vertex X j).obj a) :=
    fun a => inferInstanceAs (AGFrame (X.obj (j, a)))
  eff_have := CubeEff.vertex ι J R X j <;> eff

@[effect] lemma semi_cech [AG] :
    Can (ECAT J, EFIN ι, ECFRAME (J × Cube ι) F, semi F.Cech) := by
  eff_intro' J ι F +_
  rw [cech_test]
  eff [semi_vertex_covers]

lemma dim_test {R : Type} [CommRing R] (X : SchFT R) [Smooth X.π] (L : ℕ) :
    (∀ x, X.π.rdim x < L) ↔
      ∃ U : Fin L → X.X.Opens,
        (⨆ i, U i) = ⊤ ∧ ∀ i, SmoothDim ((U i).ι ≫ X.π) i := by
  have e (V : X.X.Opens) (z) :
      (V.ι ≫ X.π).rdim z = X.π.rdim z.val := by
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
    rfl
  constructor
  · intro h
    refine ⟨fun i => ⟨{x | X.π.rdim x = i.val}, X.π.isLocallyConstant_rdim {i.val}⟩,
      top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_,h x⟩,rfl⟩),
      fun i => ⟨inferInstance, fun z => (e _ z).trans z.prop⟩⟩
  · rintro ⟨U,cov,h⟩ x
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ ⨆ i, U i from cov.symm ▸ trivial)
    change X.π.rdim (Subtype.val (p := (· ∈ U i)) ⟨x,hi⟩) < L
    exact lt_of_eq_of_lt ((e _ ⟨x,hi⟩).symm.trans ((h i).2 _)) i.isLt

lemma semi_dim [AG] :
    Can (ERING R, ESCH R X, ALL [Smooth X.π],
      INPUT L, semi (∀ x, X.π.rdim x < L)) := by
  eff_intro' R X L
  rw [dim_test]
  eff

@[effect] lemma semi_room [AG] :
    Can (ECAT I, ECFRAME I F, INPUT L, semi (F.Room L)) := by
  unfold Frame.Room
  eff [semi_dim]

end OAI.NumberTheory.Transcendence.IntegralSearch
