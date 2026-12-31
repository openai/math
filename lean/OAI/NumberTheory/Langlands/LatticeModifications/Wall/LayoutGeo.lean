module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Layout
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.AG.CoreAffine

/-!
# Open charts and affineness of ordinary matrices
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R) (l : ℕ)

def inputsOrdIso : S.inputsOrd ≅ AffSpace (pt R.k) S.Panel where
  hom := ⟨fun v => ((),v), fun _ _ => rfl⟩
  inv := ⟨Prod.snd,fun _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma inputsOrd_affine : IsAffine S.inputsOrd := by
  obtain ⟨_,⟨e⟩⟩ := affSpacePt_isAffine (k := R.k) S.Panel
  exact ⟨_,⟨e ≪≫ S.inputsOrdIso.symm⟩⟩

lemma inputsOrd_affSpace_affine (ι : Type) : IsAffine (AffSpace S.inputsOrd ι) := by
  obtain ⟨A,⟨e⟩⟩ := S.inputsOrd_affine
  let e' : AffSpace (Spec A) ι ≅ AffSpace S.inputsOrd ι :=
    { hom := AffSpace.map e.hom _
      inv := AffSpace.map e.inv _
      hom_inv_id := by rw [← AffSpace.map_comp,e.hom_inv_id,AffSpace.map_id]
      inv_hom_id := by rw [← AffSpace.map_comp,e.inv_hom_id,AffSpace.map_id] }
  exact ⟨_,⟨asIso (AffSpace.ofSpec _ _) ≪≫ e'⟩⟩

private lemma glyph_geo : IsAffine (S.table l) ∧ OpenImm (S.glyph l) := by
  refine aff_open_of_unit _ (affSpacePt_isAffine _) (fun e => glyph_injective e) ?_
  intro A z
  exact ⟨glyphTint z,fun f => by rw [glyph_range,map_glyphTint]⟩

lemma table_affine : IsAffine (S.table l) := (S.glyph_geo l).1

lemma glyph_open : OpenImm (S.glyph l) := (S.glyph_geo l).2

private lemma hand_geo : IsAffine (S.court l) ∧ OpenImm (S.hand l) := by
  refine aff_open_of_unit _ (S.inputsOrd_affSpace_affine _) (fun e => hand_injective e) ?_
  intro A z
  exact ⟨handTint z,fun f => by rw [hand_range,map_handTint]⟩

lemma court_affine : IsAffine (S.court l) := (S.hand_geo l).1

lemma hand_open : OpenImm (S.hand l) := (S.hand_geo l).2

private lemma paw_geo : IsAffine (S.castle l) ∧ OpenImm (S.paw l) := by
  refine aff_open_of_unit _ (affSpacePt_isAffine _) (fun e => paw_injective e) ?_
  intro A z
  exact ⟨pawTint z,fun f => by rw [paw_range,map_pawTint]⟩

lemma castle_affine : IsAffine (S.castle l) := (S.paw_geo l).1

lemma paw_open : OpenImm (S.paw l) := (S.paw_geo l).2

instance : IsIso (S.script l) :=
  (S.table_affine l).isIso_corePerfection _

instance : IsIso (S.wax l) :=
  (S.castle_affine l).isIso_corePerfection _

private lemma core_open {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    [PerfectRing k p] {X Y : Space k} (hX : IsAffine X) (hY : IsAffine Y)
    {f : X ⟶ Y} (hf : OpenImm f) : OpenImm (f.onCore p) := by
  have := hX.isIso_corePerfection p
  have := hY.isIso_corePerfection p
  have e : f.onCore p ≫ Y.corePerfection p = X.corePerfection p ≫ f.perfection p := by
    apply perfection.hom_ext
    rw [Category.assoc,Category.assoc,corePerfection_proj,Hom.onCore_coreProj,
      Hom.perfection_proj,← Category.assoc,corePerfection_proj]
  apply OpenImm.of_comp (g := Y.corePerfection p)
  rw [e]
  exact (OpenImm.of_isIso _).comp (hf.perfection p)

/-- Coordinates for perfect actors. -/
abbrev fieldTent : Space R.k :=
  (AffSpace (pt R.k) (S.Full l)).perfection R.p

def fields : S.festival l ⟶ S.fieldTent l :=
  (S.hand l ≫ AffSpace.map (toPt _) _).onCore R.p ≫
    perfection.homLift R.p ((AffSpace ..).coreProj R.p)

lemma fields_open : OpenImm (prod.lift (S.theme l) (S.fields l)) := by
  let T := AffSpace (pt R.k) (S.Full l)
  have : IsIso (T.corePerfection R.p) :=
    (affSpacePt_isAffine _).isIso_corePerfection R.p
  let e : (AffSpace S.inputsOrd (S.Full l)).onCore R.p ≅ S.inputs ×ₛ T.onCore R.p :=
    { hom := ⟨fun x => (x.1,(),x.2), fun _ _ => rfl⟩
      inv := ⟨fun x => (x.1,x.2.2), fun _ _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  change OpenImm ((S.hand l).onCore R.p ≫ e.hom ≫ prod.map (𝟙 _) (T.corePerfection R.p))
  refine (core_open R.p (S.court_affine l) (S.inputsOrd_affSpace_affine _)
      (S.hand_open l)).comp ?_
  have : IsIso (prod.map (𝟙 S.inputs) (T.corePerfection R.p)) := by
    rw [Space.isIso_iff_bijective]
    intro A
    exact Function.bijective_id.prodMap ((Space.isIso_iff_bijective (T.corePerfection R.p)).mp inferInstance A)
  have : IsIso e.hom := ⟨e.inv, rfl, rfl⟩
  exact (OpenImm.of_isIso e.hom).comp
    (OpenImm.of_isIso (prod.map (𝟙 S.inputs) (T.corePerfection R.p)))

end Shape

namespace Reframe

variable {R : Roster} {S : Shape R} {X : Space R.k} (l : ℕ) (q : X ⟶ S.inputs)

def plot : arrows l q ⟶ X ×ₛ S.fieldTent l :=
  prod.lift (src _ q) (mask _ q ≫ S.fields l)

@[reassoc (attr := simp)] lemma plot_fst : plot l q ≫ prod.fst = src l q := rfl

lemma plot_open : OpenImm (plot l q) := by
  apply (S.fields_open l).base (a := mask l q) (c := prod.map q (𝟙 _))
  refine IsPullback.of_bot (v₂₁ := prod.fst) (v₂₂ := prod.fst)
    (h₃₁ := q) (mask_isPullback l q) ?_ ?_
  · apply prod.hom_ext _ rfl
    exact (mask_isPullback l q).w
  · refine Space.isPullback_of_app rfl ?_ ?_
    · intro A _ _ h h'
      have e := congrArg Prod.snd h
      exact Prod.ext h' e
    · intro A y x h
      exact ⟨(x,y.2), Prod.ext h.symm rfl, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe
