module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Special
public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaReduction
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Construction of the crystalline operations

Under the tray comparison theorem (`Tray.Poincare`), construct pullback
operations of maps of reductions on cell de Rham cohomology.
This yields `Deep.Crys.comparisonOp` with its cup-product compatibility.

We use full-length (`⊤`) coarse tray evaluation and the special fiber.
With a model as in `Frob.Model` we thus have
```
U(special) ← U(residue of Ω) → plus(Ω) ← Ω.
```
The left arrow is an isomorphism on stalks over a homeomorphism;
the right one is a quasi-isomorphism; the middle one becomes a
quasi-isomorphism under our coordinate condition. The resulting
comparison on cohomology is `Model.eval`. We also check compatibility
with fine tray evaluation on the model with fine (zero-PD-ideal)
base.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg Cx.H Cx.Pairing.H
  TraySh.U TraySh.U.map

variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {A A' : Cell J} {i j k : ℤ}

namespace TrayCoeffs.Map

variable {S T : Sites J}
variable {M : TrayCoeffs S} {N : TrayCoeffs T} {f : T.Map S}

lemma hunit (u : Map f M N) (x) :
    u.hcell A i (M.cdga.hunit A i x) =
      N.cdga.hunit A i (f.hcellZ A i x) :=
  CDGACoeffs.hunit_naturality u.cdga.arrow A i x

lemma hunit_vert {M' : TrayCoeffs S} (u : M.Hom M') (x) :
    u.hcell A i (M.cdga.hunit A i x) = M'.cdga.hunit A i x := by
  rw [u.hunit, Sites.Map.hcellZ_id]
  rfl

lemma hcup (u : Map f M N) (a : J) (e : i + j = k) (x y) :
    u.hcell (Cell.single a) k (M.cdga.hcup e x y) =
      N.cdga.hcup e (u.hcell _ i x) (u.hcell _ j y) :=
  u.cdga.arrow.hcup a e x y

lemma hact {R R' : Type} [CommRing R] [CommRing R']
    {c : M.cdga.ConstMap R} {c' : N.cdga.ConstMap R'} {σ : R →+* R'}
    (u : Map f M N) (h : c.Maps c' σ u.cdga.arrow)
    (r x) :
    u.hcell A i (c.act r x) = c'.act (σ r) (u.hcell A i x) :=
  h.hcell_act r x

lemma bijective_hcell_of_rg (u : Map f M N)
    (h : ∀ j, (u.cdga.cx.app j).rg.Qiso) (A : Cell J) (i : ℤ) :
    Function.Bijective (u.hcell A i) :=
  A.qiso_cohNat (f := u.cdga.cx.rg) (fun _ => h _) i

end TrayCoeffs.Map

lemma TraySh.Map.FQ.qiso_rg_of_closed
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {M : TraySh (TopSite X)} {N : TraySh (TopSite Y)} {f : Geom (TopSite Y) (TopSite X)}
    {u : TraySh.Map f M N} (h : u.FQ) (hf : Topology.IsClosedEmbedding f)
    (ha : ∀ x ∉ Set.range f, (M.cdga.cx.stalk x).Acyclic) :
    u.cdga.cx.rg.Qiso :=
  u.cdga.cx.qiso_rg_of_closed hf h.cx ha ⟨0, fun y => (N.stalk y).isGE_zero (N.stalk y).nonneg⟩

namespace DiffCoeffs.AllowsBase

variable {X Y : Sites J}
variable {B : PLRing.{0, 0}} {P : PLRingCoeffs.{_, 0, 0} X}
    {D : DiffCoeffs P} {c : PLRingCoeffs.Chart B P}
    (h : D.AllowsBase c) (d : PDBase B)

abbrev crystal := (h.drop_valid d).univ ⊤
abbrev crystalBase := (h.drop_valid d).base ⊤
abbrev expand := (h.tray d).plusBase ⊤

variable [Tray.Poincare.{0}] (hs : d.tray.Safe ⊤)

include hs in
lemma expand_bijective (A : Cell J) (i : ℤ) :
    Function.Bijective ((h.expand d).hcell A i) :=
  (TrayCoeffs.plusBase_fq (h.tray d).at_top (h.tray_safe d hs)).bijective_hcell ..

/-- Coarse evaluation on cell cohomology. -/
def cev (hs : d.tray.Safe ⊤) (A : Cell J) (i : ℤ) :
    (h.crystal d).hcell A i →+ (h.tray d).hcell A i :=
  (AddEquiv.ofBijective _ (h.expand_bijective d hs A i)).symm.toAddMonoidHom.comp
    ((h.coarse d ⊤).hcell A i)

lemma expand_cev (x) :
    (h.expand d).hcell A i (h.cev d hs A i x) =
      (h.coarse d ⊤).hcell A i x :=
  (AddEquiv.ofBijective _ (h.expand_bijective d hs A i)).apply_symm_apply _

lemma cev_bijective (good : D.GoodBase c) (A : Cell J) (i : ℤ) :
    Function.Bijective (h.cev d hs A i) :=
  (AddEquiv.ofBijective _ (h.expand_bijective d hs A i)).symm.bijective.comp <|
    (h.coarse_fq d good hs).bijective_hcell A i

lemma cev_unit (x) :
    h.cev d hs A i ((h.crystal d).cdga.hunit A i x) =
      (h.tray d).cdga.hunit A i x := by
  apply (h.expand_bijective d hs A i).injective
  rw [expand_cev, (h.expand d).hunit_vert]
  exact (h.coarse d ⊤).hunit_vert _

lemma cev_act (r x) :
    h.cev d hs A i ((h.crystalBase d).scal.act r x) =
      (h.base d).scal.act r (h.cev d hs A i x) := by
  apply (h.expand_bijective d hs A i).injective
  rw [(h.expand d).hact ((h.base d).scal_post rfl), expand_cev, expand_cev]
  exact (h.coarse d ⊤).hact (h.coarse_scal d) r x

lemma cev_cup (a : J) (e : i + j = k) (x y) :
    h.cev d hs (Cell.single a) k ((h.crystal d).cdga.hcup e x y) =
      (h.tray d).cdga.hcup e (h.cev d hs _ i x) (h.cev d hs _ j y) := by
  apply (h.expand_bijective d hs _ k).injective
  rw [(h.expand d).hcup, expand_cev, expand_cev, expand_cev]
  exact (h.coarse d ⊤).hcup a e x y

lemma hpull_cev (g : A ⟶ A') (x) :
    (h.tray d).hpull g i (h.cev d hs A' i x) =
      h.cev d hs A i ((h.crystal d).hpull g i x) := by
  apply (h.expand_bijective d hs _ i).injective
  rw [← (h.expand d).hpull_hcell, expand_cev, expand_cev]
  exact (h.coarse d ⊤).hpull_hcell g x

set_option maxHeartbeats 500000 in
lemma hpre_cev (K : I ⥤ J) (A : Cell I) (x) :
    (h.tray d).hpre K A i (h.cev d hs _ i x) =
      (h.reindex K).cev d hs A i ((h.crystal d).hpre K A i x) := by
  apply ((h.reindex K).expand_bijective d hs _ i).injective
  have e := (h.expand d).hpre_hcell K A (h.cev d hs (A.map K) i x)
  have f := congrArg (((h.tray d).plus ⊤).hpre K A i) (h.expand_cev d hs x)
  have g := (h.coarse d ⊤).hpre_hcell K A x
  have k := (h.reindex K).expand_cev d hs ((h.crystal d).hpre K A i x)
  exact e.symm.trans (f.trans (g.trans k.symm))

lemma cev_nat {C : PLRing.{0, 0}} {Q : PLRingCoeffs.{_, 0, 0} Y}
    {E : DiffCoeffs Q} {c' : PLRingCoeffs.Chart C Q}
    (k : E.AllowsBase c') (e : PDBase C) (ks : e.tray.Safe ⊤)
    {φ : B.Hom C} (m : d.Map e φ)
    {f : Y.Map X} {p : PLRingCoeffs.Map f P Q}
    (hp : D.Allows E p) (s : c.post p = c'.pre φ) (x) :
    (h.map d k e m hp s).hcell A i (h.cev d hs A i x) =
      k.cev e ks A i ((h.coarseU d k e le_rfl m hp s).hcell A i x) := by
  apply (k.expand_bijective e ks _ i).injective
  rw [expand_cev]
  have w : ((h.map d k e m hp s).plus le_rfl).pre (h.expand d) =
      (h.map d k e m hp s).post (k.expand e) :=
    TrayCoeffs.Map.plus_base ..
  rw [TrayCoeffs.Map.hcell_pre_post w.symm, expand_cev]
  exact (TrayCoeffs.Map.hcell_pre_post (h.coarse_nat d k e le_rfl m hp s).symm x).symm

lemma cev_fine (hf : d.π = 0) (x) :
    h.cev d hs A i ((h.dropU d (c.valid_zero d hf) ⊤).hcell A i x) =
      (h.fineFull d hf (h.tray d).at_top).hcell A i x := by
  rw [← coarse_fineFull, TrayCoeffs.Map.hcell_post, TrayCoeffs.Map.hcell_pre,
    ← expand_cev _ _ hs, ← TrayCoeffs.Map.hcell_pre]
  simp only [expand, TrayCoeffs.plusRetract_base, TrayCoeffs.Map.hcell_id, AddMonoidHom.id_apply]

end DiffCoeffs.AllowsBase

namespace Deep.Crys

open LogFam PLRingCoeffs.Chart

abbrev Base.pdb (a : Base) : PDBase a.B :=
  .principal _ a.log a.cancel a.pd a.nil

variable {a b c : Base}
variable {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S} {H : J ⥤ LogFam c.S}

lemma Base.safe_pdb (a : Base) (d : PDBase a.B) : d.tray.Safe ⊤ :=
  d.tray_safe.mpr (fun _ => a.safe)

lemma Base.Hom.pdb (u : a ⟶ b) : b.pdb.Map a.pdb u.scal := u.dp

lemma HasCoord.good (h : HasCoord F) : (diffs F).GoodBase (a.chart.fam F) :=
  a.affine.fam_good a.cancel h

namespace Model

variable (X : Model a F) (Y : Model b G)

abbrev spChart := (a.chart.pull a.ι).fam X.special

include X in
lemma allows : (diffs F).AllowsBase (a.chart.fam F) :=
  a.chart.fam_allows F X.cancel

lemma reduction : (a.chart.fam F).IsReduction a.pdb X.ι.plsMap X.spChart :=
  a.chart.fam_isReduction _ X.ι X.red

lemma valid : X.spChart.Valid a.pdb := X.reduction.valid

/-- Universal tray on the special fiber. -/
abbrev crystal := X.valid.univ ⊤
abbrev scal := (X.valid.base ⊤).scal

abbrev specialize : TrayCoeffs.Map X.ι.sitesMap (X.allows.crystal a.pdb) X.crystal :=
  X.reduction.specialize X.allows ⊤

lemma specialize_bijective (A : Cell J) (i : ℤ) :
    Function.Bijective (X.specialize.hcell A i) := by
  apply TrayCoeffs.Map.bijective_hcell_of_rg
  intro j
  have h := (X.red j).homeo a.nil'
  exact ((X.reduction.specialize_iso X.allows ⊤).fq j).qiso_rg_of_closed h.isClosedEmbedding
    (fun x hx => False.elim (hx (h.surjective x)))

variable {X Y}

abbrev Map.crystal (f : X.Map Y) :
    TrayCoeffs.Map f.sp.sitesMap Y.crystal X.crystal :=
  Y.valid.map X.valid le_rfl f.base.pdb f.sp.plsMap
    (PLRingSh.Chart.fam_nat f.base.pull_sp f.sp)

lemma Map.crystal_scal (f : X.Map Y) :
    Y.scal.Maps X.scal f.base.scal.ring f.crystal.cdga.arrow :=
  Y.valid.map_scal ..

lemma id_crystal :
    X.id.crystal.arrow = .id X.crystal := by
  rw [← TrayCoeffs.Map.id_arrow, Map.crystal, ← X.valid.map_id]
  exact Valid.map_arrow_congr rfl DMap.plsMap_id

lemma Map.trans_crystal {Z : Model c H} (f : X.Map Y) (g : Y.Map Z) :
    (f.trans g).crystal.arrow = f.crystal.arrow.comp g.crystal.arrow := by
  rw [← TrayCoeffs.Map.comp_arrow, crystal, crystal, crystal, Valid.comp_map]
  exact Valid.map_arrow_congr rfl (f.sp.plsMap_comp g.sp)

lemma Map.crystal_whisker (f : X.Map Y) (K : I ⥤ J) :
    (f.whisker K).crystal = f.crystal.reindex K := rfl

variable (X Y)

lemma ofLift_pl (u : a ⟶ b) (f : DMap F G u.hom) :
    (X.ofLift Y u f).sp.plsMap.arrow.comp Y.ι.plsMap.arrow =
      X.ι.plsMap.arrow.comp f.plsMap.arrow := by
  rw [← DMap.plsMap_comp, ← DMap.plsMap_comp]
  exact congrArg (fun η => (LogSch.plsMap η).arrow) (show
      (Y.ι.comp (X.ofLift Y u f).sp).total = (f.comp X.ι).total from
        NatTrans.ext (funext fun j => ofLift_app u f j))

variable [Tray.Poincare.{0}]

def cev (A : Cell J) (i : ℤ) :
    (X.allows.crystal a.pdb).hcell A i →+ hcell F A i :=
  X.allows.cev a.pdb (a.safe_pdb _) A i

/-- Evaluation to de Rham cohomology. -/
def eval (A : Cell J) (i : ℤ) :
    X.crystal.hcell A i →+ hcell F A i :=
  (X.cev A i).comp <|
    (AddEquiv.ofBijective _ (X.specialize_bijective A i)).symm.toAddMonoidHom

lemma eval_specialize (x) :
    X.eval A i (X.specialize.hcell A i x) = X.cev A i x :=
  congrArg (X.cev A i) ((AddEquiv.ofBijective _ (X.specialize_bijective A i)).symm_apply_apply x)

lemma eval_bijective (h : HasCoord F) (A : Cell J) (i : ℤ) :
    Function.Bijective (X.eval A i) :=
  (X.allows.cev_bijective a.pdb (a.safe_pdb _) h.good A i).comp
    (AddEquiv.ofBijective _ (X.specialize_bijective A i)).symm.bijective

lemma eval_unit (x) :
    X.eval A i (X.crystal.cdga.hunit A i (X.ι.sitesMap.hcellZ A i x)) =
      hunit F A i x := by
  rw [← X.specialize.hunit, eval_specialize]
  exact X.allows.cev_unit a.pdb (a.safe_pdb _) x

lemma eval_act (r : a.B.A) (x) :
    letI := drScalar F a.sec
    X.eval A i (X.scal.act r x) = r • X.eval A i x := by
  obtain ⟨y, rfl⟩ := (X.specialize_bijective A i).surjective x
  let := drScalar F a.sec
  have e : X.specialize.hcell A i ((X.allows.crystalBase a.pdb).scal.act r y) =
      X.scal.act r (X.specialize.hcell A i y) :=
    X.specialize.hact (X.reduction.specialize_scal X.allows ⊤) r y
  rw [← e, eval_specialize, eval_specialize]
  exact X.allows.cev_act _ (a.safe_pdb _) r y

lemma eval_cup (s : J) (e : i + j = k) (x y) :
    X.eval (Cell.single s) k (X.crystal.cdga.hcup e x y) =
      hcup F e (X.eval _ i x) (X.eval _ j y) := by
  obtain ⟨x, rfl⟩ := (X.specialize_bijective _ _).surjective x
  obtain ⟨y, rfl⟩ := (X.specialize_bijective _ _).surjective y
  rw [← X.specialize.hcup, eval_specialize, eval_specialize, eval_specialize]
  exact X.allows.cev_cup _ (a.safe_pdb _) s e x y

lemma hpull_eval (g : A ⟶ A') (x) :
    hpull F g i (X.eval A' i x) = X.eval A i (X.crystal.hpull g i x) := by
  obtain ⟨x, rfl⟩ := (X.specialize_bijective _ _).surjective x
  rw [X.specialize.hpull_hcell, eval_specialize, eval_specialize]
  exact X.allows.hpull_cev _ (a.safe_pdb _) g x

lemma hpre_eval (K : I ⥤ J) (A : Cell I) (x) :
    hpre F K A i (X.eval _ i x) = (X.whisker K).eval A i (X.crystal.hpre K A i x) := by
  obtain ⟨x, rfl⟩ := (X.specialize_bijective _ _).surjective x
  rw [X.specialize.hpre_hcell, eval_specialize]
  refine Eq.trans ?_ ((X.whisker K).eval_specialize ((X.allows.crystal a.pdb).hpre K A i x)).symm
  exact X.allows.hpre_cev _ (a.safe_pdb _) K A x

lemma eval_nat (u : a ⟶ b) (f : DMap F G u.hom) (x) :
    X.eval A i ((X.ofLift Y u f).crystal.hcell A i x) = f.hcell A i (Y.eval A i x) := by
  obtain ⟨x, rfl⟩ := (Y.specialize_bijective _ _).surjective x
  have s := PLRingSh.Chart.fam_nat u.pull f
  let g := Y.allows.coarseU b.pdb X.allows a.pdb (le_refl ⊤) u.pdb f.allows s
  have e : (X.ofLift Y u f).crystal.hcell A i (Y.specialize.hcell A i x) =
      X.specialize.hcell A i (g.hcell A i x) :=
    TrayCoeffs.Arrow.hcell_square
      (Y.reduction.specialize_nat Y.allows X.reduction X.allows (le_refl ⊤) u.pdb
        f.allows s _ (X.ofLift_pl Y u f)) x
  rw [e, eval_specialize, eval_specialize]
  exact (Y.allows.cev_nat b.pdb (b.safe_pdb _) X.allows a.pdb (a.safe_pdb _)
    u.pdb f.allows s x).symm

section

variable (d : PDBase a.B) (hf : d.π = 0)

/-- From fine U of the model to coarse U of its special fiber. -/
abbrev ofFine :
    TrayCoeffs.Map X.ι.sitesMap (((a.chart.fam F).valid_zero d hf).univ ⊤) X.crystal :=
  ((a.chart.fam F).valid_zero d hf).map X.valid le_rfl
    (d.map_of_zero a.pdb hf (.id _)) X.ι.plsMap X.reduction.comm

section
omit [Tray.Poincare.{0}]
private abbrev dmap (F : J ⥤ LogFam a.S) := DMap.ofHom (𝟙 F)
private lemma dmap_w :
    (a.chart.fam F).post (dmap F).plsMap = (a.chart.fam F).pre (.id _) :=
  PLRingSh.Chart.fam_nat (show a.chart.pull (𝟙 _) = a.chart.pre (.id _) from
    a.chart.pull_id) (dmap F)

private abbrev bridge :=
  X.allows.coarseU d X.allows a.pdb (le_refl ⊤) (d.map_of_zero a.pdb hf (.id _))
    (dmap F).allows dmap_w

private abbrev fst (hf : d.π = 0) :=
  X.allows.dropU d ((a.chart.fam F).valid_zero d hf) ⊤

open TrayCoeffs.Map (comp_arrow)
open PLRingCoeffs

attribute [local irreducible] Diff.AllowsBase.tray Diff.AllowsBase.incl
private lemma bridge_comp :
    X.specialize.arrow.comp ((X.bridge d hf).arrow.comp (X.fst d hf).arrow) =
      (X.ofFine d hf).arrow := by
  rw [← comp_arrow, ← comp_arrow]
  unfold specialize Chart.IsReduction.specialize bridge fst
    DiffCoeffs.AllowsBase.coarseU DiffCoeffs.AllowsBase.dropU ofFine
  let c := a.chart.fam F
  let v := c.valid_zero d hf
  let m := d.map_of_zero a.pdb hf (.id _)
  let g := (X.allows.map d X.allows a.pdb m (dmap F).allows dmap_w).res
  have h₁ : c.post (X.allows.drop d) = (c.post (X.allows.drop d)).pre (.id _) :=
    (Chart.pre_id _).symm
  have h₂ := X.allows.drop_nat d X.allows a.pdb m (dmap F).allows dmap_w
  have h₃ : (c.post (X.allows.drop a.pdb)).post (X.reduction.lift X.allows) =
      X.spChart.pre (.id _) :=
    (X.reduction.lift_comm X.allows).trans (Chart.pre_id _).symm
  have c₁ := Valid.comp_map v (X.allows.drop_valid d) (X.allows.drop_valid a.pdb)
    (le_refl (⊤ : ℕ∞)) m g h₂ (le_refl (⊤ : ℕ∞)) d.map_id (X.allows.drop d) h₁
  have c₂ := Valid.comp_map v (X.allows.drop_valid a.pdb) X.valid (le_refl (⊤ : ℕ∞))
    a.pdb.map_id (X.reduction.lift X.allows) h₃ (le_refl (⊤ : ℕ∞)) (m.mapComp d.map_id)
    (g.comp (X.allows.drop d)) (Valid.map_comp_chart h₂ h₁)
  erw [c₁, c₂]
  apply Valid.map_arrow_congr (h' := X.reduction.comm.trans (Chart.pre_id _).symm) rfl
  rw [PLRingCoeffs.Map.comp_arrow, PLRingCoeffs.Map.comp_arrow, ← PLRingCoeffs.Map.pre_arrow,
    DiffCoeffs.AllowsBase.map_drop, PLRingCoeffs.Map.post_arrow, dmap, DMap.plsMap_id,
    Arrow.comp_id, IsReduction.lift_drop_arrow]

end

private lemma cev_bridge (x) :
    X.cev A i ((X.bridge d hf).hcell A i x) =
      X.allows.cev d (a.safe_pdb _) A i x := by
  refine Eq.trans (X.allows.cev_nat d (a.safe_pdb _) X.allows a.pdb (a.safe_pdb _)
    (d.map_of_zero a.pdb hf (.id _)) (dmap F).allows dmap_w x).symm ?_
  exact DFunLike.congr_fun (DMap.hcell_id (F := F) A i) _

lemma eval_ofFine (x) :
    X.eval A i ((X.ofFine d hf).hcell A i x) =
      (X.allows.fineFull d hf (X.allows.tray d).at_top).hcell A i x := by
  rw [← TrayCoeffs.Map.arrow_hcell, ← bridge_comp, TrayCoeffs.Arrow.hcell_comp_apply,
    TrayCoeffs.Arrow.hcell_comp_apply, TrayCoeffs.Map.arrow_hcell,
    TrayCoeffs.Map.arrow_hcell, eval_specialize, cev_bridge]
  exact X.allows.cev_fine d (a.safe_pdb _) hf x

end

variable {X Y}

namespace Map

attribute [local irreducible] Diff.AllowsBase.tray Diff.AllowsBase.incl

/-- The comparison pullback. -/
def pull (f : X.Map Y) (h : HasCoord G) (A : Cell J) (i : ℤ) :
    hcell G A i →+ hcell F A i :=
  (X.eval A i).comp <| (f.crystal.hcell A i).comp <|
    (AddEquiv.ofBijective _ (Y.eval_bijective h A i)).symm.toAddMonoidHom

lemma pull_eval (f : X.Map Y) (h : HasCoord G) (x) :
    f.pull h A i (Y.eval A i x) =
      X.eval A i (f.crystal.hcell A i x) :=
  congrArg (fun z => X.eval A i (f.crystal.hcell A i z))
    ((AddEquiv.ofBijective _ (Y.eval_bijective h A i)).symm_apply_apply x)

lemma pull_id (X : Model a F) (h : HasCoord F) (A : Cell J) (i : ℤ) :
    X.id.pull h A i = AddMonoidHom.id _ := by
  ext x
  obtain ⟨x, rfl⟩ := (X.eval_bijective h _ _).surjective x
  rw [pull_eval, ← TrayCoeffs.Map.arrow_hcell, id_crystal, TrayCoeffs.Arrow.hcell_id]
  rfl

lemma pull_trans_eval {Z : Model c H}
    (f : X.Map Y) (g : Y.Map Z) (k : HasCoord H) (x) :
    (f.trans g).pull k A i (Z.eval A i x) =
      X.eval A i (f.crystal.hcell A i (g.crystal.hcell A i x)) := by
  rw [pull_eval, ← TrayCoeffs.Map.arrow_hcell, trans_crystal, TrayCoeffs.Arrow.hcell_comp_apply]
  rfl

lemma pull_pre {Z : Model c H} (X : Model a F)
    (u : a ⟶ b) (f : DMap F G u.hom) (g : Y.Map Z) (k : HasCoord H) (A : Cell J) (i : ℤ) :
    ((X.ofLift Y u f).trans g).pull k A i = (f.hcell A i).comp (g.pull k A i) := by
  ext x
  obtain ⟨x, rfl⟩ := (Z.eval_bijective k _ _).surjective x
  rw [pull_trans_eval, AddMonoidHom.comp_apply, pull_eval, eval_nat]

lemma pull_trans {Z : Model c H}
    (f : X.Map Y) (g : Y.Map Z) (h : HasCoord G) (k : HasCoord H) (A : Cell J) (i : ℤ) :
    (f.trans g).pull k A i = (f.pull h A i).comp (g.pull k A i) := by
  ext x
  obtain ⟨x, rfl⟩ := (Z.eval_bijective k _ _).surjective x
  rw [pull_trans_eval, AddMonoidHom.comp_apply, pull_eval, pull_eval]

variable (f : X.Map Y) (h : HasCoord G)

lemma pull_smul (A : Cell J) (i : ℤ) (r : b.B.A) (x) :
    letI := drScalar G b.sec
    letI := drScalar F a.sec
    f.pull h A i (r • x) = f.base.scal.ring r • f.pull h A i x := by
  obtain ⟨x, rfl⟩ := (Y.eval_bijective h _ _).surjective x
  rw [← eval_act, pull_eval, pull_eval, f.crystal.hact f.crystal_scal, eval_act]

lemma pull_naturality (g : A ⟶ A') (i : ℤ) (x) :
    hpull F g i (f.pull h A' i x) =
      f.pull h A i (hpull G g i x) := by
  obtain ⟨x, rfl⟩ := (Y.eval_bijective h _ _).surjective x
  rw [pull_eval, hpull_eval, hpull_eval, pull_eval, f.crystal.hpull_hcell]

set_option maxHeartbeats 500000 in
lemma pull_whisker (K : I ⥤ J) (A : Cell I) (i : ℤ) (x) :
    hpre F K A i (f.pull h _ i x) =
      (f.whisker K).pull (h.whisker K) A i (hpre G K A i x) := by
  obtain ⟨x, rfl⟩ := (Y.eval_bijective h _ _).surjective x
  have ex := congrArg (hpre F K A i) (f.pull_eval (A := A.map K) (i := i) h x)
  have ey := congrArg ((f.whisker K).pull (h.whisker K) A i) (Y.hpre_eval (i := i) K A x)
  have ef := X.hpre_eval (i := i) K A (f.crystal.hcell (A.map K) i x)
  have eg := (f.whisker K).pull_eval (A := A) (i := i) (h.whisker K) (Y.crystal.hpre K A i x)
  have ec := congrArg ((X.whisker K).eval A i) (f.crystal.hpre_hcell K A x)
  exact ex.trans (ef.trans (ec.trans (eg.symm.trans ey.symm)))

lemma pull_hunit (A : Cell J) (i : ℤ) (x : (sites G).hcellZ A i) (y : (sites F).hcellZ A i)
    (w : f.sp.sitesMap.hcellZ A i (Y.ι.sitesMap.hcellZ A i x) =
      X.ι.sitesMap.hcellZ A i y) :
    f.pull h A i (hunit G A i x) = hunit F A i y := by
  rw [← Y.eval_unit, pull_eval, f.crystal.hunit, w, eval_unit]

lemma pull_cup (s : J) (e : i + j = k) (x y) :
    f.pull h (Cell.single s) k (hcup G e x y) =
      hcup F e (f.pull h _ i x) (f.pull h _ j y) := by
  obtain ⟨x, rfl⟩ := (Y.eval_bijective h _ _).surjective x
  obtain ⟨y, rfl⟩ := (Y.eval_bijective h _ _).surjective y
  rw [← eval_cup, pull_eval, pull_eval, pull_eval, f.crystal.hcup, eval_cup]

end Map
end Model

variable [Tray.Poincare.{0}]

/-- Crystalline pullback via coarse evaluation of the universal tray. -/
def comparisonOp : Op where
  pull := Model.Map.pull
  pull_id := Model.Map.pull_id
  pull_pre X _ _ u := Model.Map.pull_pre X u
  pull_trans := Model.Map.pull_trans
  pull_smul := Model.Map.pull_smul
  pull_naturality f h _ _ g := f.pull_naturality h g
  pull_whisker := Model.Map.pull_whisker
  pull_hunit := Model.Map.pull_hunit

lemma comparisonOp_multiplicative : comparisonOp.Multiplicative where
  pull_cup f h s _ _ _ e := f.pull_cup h s e

lemma comparisonOp_pull_eval {X : Model a F} {Y : Model b G}
    (f : X.Map Y) (h : HasCoord G) (x) :
    comparisonOp.pull f h A i (Y.eval A i x) =
      X.eval A i (f.crystal.hcell A i x) :=
  f.pull_eval h x

lemma comparisonOp_abs_eval {p : ℕ} [Fact p.Prime]
    (l : a.Lift p) (X : Model a F) (h : HasCoord F) (x) :
    comparisonOp.abs l h A i (X.eval A i x) =
      X.eval A i ((l.map X).crystal.hcell A i x) := by
  rw [comparisonOp.abs_eq l X, comparisonOp_pull_eval]

end Deep.Crys
end OAI.NumberTheory.Transcendence
