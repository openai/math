module

import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Evaluation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Connection
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.HorizontalLifts
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods

/-!
# Horizontal analytic sections realize sections in the Betti local system

Here, existence of such a section means a class on the total space
over the disk, with the right evaluations in every fiber.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace LogFam

variable {K : Type} [Field K] {p : K[X]} {σ : K →+* ℂ}
  {U : Opens ℂ}

def Flow (X : Cell (SchFT (Loc p))) (i : ℤ)
    (op : AddMonoid.End (X.HN i)) : Prop :=
  ∀ {σ : K →+* ℂ} (U : Opens ℂ) (b : LineProbe p σ U)
    {n : Type} [Fintype n] (e : n → X.HN i) (C : n → n → Loc p),
    (∀ j, op (e j) = ∑ l, C l j • e l) →
    ∀ f : n → ℂ → ℂ,
    (∀ l, ∀ z : U, HasDerivAt (f l) (-(∑ j, b.eval z (C l j) * f j z)) z) →
      ∃ x : X.probeB b.probe ℂ i, ∀ z : U,
        X.evB ℂ i b.probe z rfl x =
          ∑ l, f l z • X.periodN (b.eval z) i (e l)

namespace LineProbe

variable (b : LineProbe p σ U)

def hol : Loc p →+* HolFunc U :=
  HolFunc.polyAway _ σ p fun z => (b.spec z).mem

lemma hol_disk : QC.IsDiskMap σ (Loc.c p) (coord p) b.hol :=
  HolFunc.isDiskMap_polyAway _ _ _ _

lemma eval_hol (z : U) :
    (HolFunc.eval z).toRingHom.comp b.hol = b.eval z := by
  refine (b.spec z).unique ?_ |>.symm
  refine ⟨RingHom.ext fun a => ?_, ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, b.hol_disk.map_base]
    rfl
  · rw [RingHom.comp_apply, b.hol_disk.map_coord]
    rfl

lemma hol_apply (a : Loc p) (z : U) : b.hol a z = b.eval z a :=
  DFunLike.congr_fun (b.eval_hol z) a

lemma hol_ode {n : Type} [Fintype n] (C : n → n → Loc p)
    (f : n → ℂ → ℂ)
    (h : ∀ l, ∀ z : U, HasDerivAt (f l) (-(∑ j, b.eval z (C l j) * f j z)) z) :
    ∃ g : n → HolFunc U,
      (∀ l, ∀ z : U, g l z = f l z) ∧
      ∀ l, b.hol 1 * HolFunc.derivative (g l) + ∑ j, b.hol (C l j) * g j = 0 := by
  have a (l) : AnalyticOnNhd ℂ (f l) U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (h l ⟨z,hz⟩).differentiableAt.differentiableWithinAt) U.isOpen
  let g (l) := HolFunc.mk (f l) (a l)
  refine ⟨g, fun _ _ => rfl, fun l => ?_⟩
  rw [map_one, one_mul, add_eq_zero_iff_eq_neg]
  refine HolFunc.ext fun z => ((g l).hasDerivAt z).unique ?_
  simp only [HolFunc.neg_apply, HolFunc.sum_apply, HolFunc.mul_apply, b.hol_apply]
  exact (h l z).congr_of_eventuallyEq (HolFunc.event_mk ..)

end LineProbe

namespace FlowProof

variable {J : Type} [SmallCategory J] (F : J ⥤ SchFT (Loc p)) (sm : ∀ j, Smooth (F.obj j).π)
    (b : LineProbe p σ U)

def disk (sm : ∀ j, Smooth (F.obj j).π) : OpenDisk where
  k := K
  R := Loc p
  S := _
  p := Loc.proj p
  w := Loc.dt p
  J := J
  F := F ⋙ ofSFT _
  h j := inferInstanceAs (IsSFT (F.obj j).π)
  tr := cell_transverse sm
  smooth j := by
    have := Loc.smooth p
    have := sm j
    change Smooth ((F.obj j).π ≫ Sp.map (Loc.c p))
    infer_instance
  s := 𝟙 _
  g := Loc.c p
  t := coord p
  d := 1
  base := Category.id_comp _
  deriv := by
    obtain ⟨d, hd, _⟩ := Loc.derivative p
    exact hd ▸ Loc.deriv p d hd _
  κ := σ
  U := U
  σ := b.hol
  disk := b.hol_disk
  e := b.probe
  he z := (Scheme.pt.pt_id _).trans (congrArg Sp.pt (b.eval_hol z).symm)

lemma trivial : (disk F b sm).Trivial :=
  fun _ => LogSch.trivialAt_units _

def special {Y : J ⥤ SchFT ℂ} (z : U) (c : SFT.CartNat (Sp.map (b.eval z)) Y F) :
    (disk F b sm).Special where
  z := z
  u := LogSch.unitsMap _
  Y := Y
  a := c.units
  c := c
  hc _ := rfl
  hz := Geo.hol_pt_comp (RingHom.id_comp _)

attribute [local irreducible] DR katz Cell.mapN

variable (W : Cell J) (i : ℤ) {n : Type} [Fintype n]

lemma pull {Y : J ⥤ SchFT ℂ} (z : U) (c : SFT.CartNat (Sp.map (b.eval z)) Y F)
    (x : (W.map F).HN i) :
    (W.mapN Y i).symm (c.units.hcell W i (W.mapN F i x)) =
      (W.cartAlong c).pullN i x :=
  (W.mapN Y i).symm_apply_eq.mpr (W.mapN_pull c x).symm

attribute [local irreducible] DMap.hcell

lemma descend [Geo.Comparison] (z : U) {Y : J ⥤ SchFT ℂ}
    (c : SFT.CartNat (Sp.map (b.eval z)) Y F)
    (e : n → (W.map F).HN i) (f : n → ℂ)
    (y : (W.map F).HB (Sp.pt (b.eval z)) ℂ i)
    (h : (W.map Y).PeriodNRel (.id _) i
      (∑ l, f l • (W.mapN Y i).symm (c.units.hcell W i (W.mapN F i (e l))))
      ((W.cartAlong c).pullB ℂ i (Geo.hol_pt_comp (RingHom.id_comp _)) y)) :
    y = ∑ l, f l • (W.map F).periodN (b.eval z) i (e l) := by
  apply ((W.isCart_cartAlong c).bijective_pullB ℂ i
    (Geo.hol_pt_comp (RingHom.id_comp _))).injective
  rw [← (Cell.period_eq_iff ..).mpr h.periodRel]
  simp only [pull, map_sum, map_smul, Cell.Along.pullB_periodN_complex]

variable [Geo.Comparison] [Betti.AnRegular]

include sm in
theorem flow_cell :
    Flow (W.map F) i (cellOp W F i) := by
  intro σ U b n _ e C he f hf
  have he' (j) : katz (F ⋙ ofSFT _) (Loc.proj p) (Loc.dt p) W i (W.mapN F i (e j)) =
      ∑ l, C l j • W.mapN F i (e l) := by
    rw [←cell_katz, he]
    simp only [map_sum, map_smul]
  obtain ⟨g,hg,ode⟩ := b.hol_ode C f hf
  obtain ⟨x,hx⟩ := (disk F b sm).solve W i (trivial F sm b)
    (fun j => W.mapN F i (e j)) g C he' ode
  refine ⟨x,fun z => ?_⟩
  simp_rw [← hg]
  let c := SFT.cartNat F (Sp.map (b.eval z))
  exact descend F b W i z c e (fun l => g l z) _ (hx (special F sm b z c))

theorem flow_point (X : SchFT (Loc p)) (hx : Smooth X.π) :
    Flow (Cell.single X) i (pointOp X i) :=
  cell_single ((Functor.const (Discrete Unit)).obj X) (fun _ => hx) ⟨()⟩ i
    (fun Y d => Flow Y i d) (flow_cell _ (fun _ => hx) _ _)

end FlowProof

open ZArrow in
lemma induce {C : Type*} [Category* C] (X : Cell C) :
    ∃ W : Cell (InducedCategory C X.X), W.map (inducedFunctor X.X) = X := by
  let F := inducedFunctor X.X
  let W := X.lift F (fun i => i) (fun _ => Iso.refl _)
    (fun _ _ => mapZ_surjective F _)
  refine ⟨W, (Cell.mk.injEq ..).mpr ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    heq_of_eq (funext fun i => funext fun j => ?_)⟩⟩
  change mapZ F (W.d i j) = _
  rw [Cell.mapZ_lift_d]
  change ZArrow.comp (FreeAbelianGroup.of (𝟙 _))
    (ZArrow.comp (X.d i j) (FreeAbelianGroup.of (𝟙 _))) = _
  simp

open FlowProof

theorem exists_flow [Geo.Comparison] [Betti.AnRegular]
    (X : Cell (SchFT (Loc p))) (sm : ∀ j, Smooth (X.X j).π)
    (i : ℤ) :
    ∃ op, Flow X i op ∧ Leibniz p op := by
  obtain ⟨W,h⟩ := induce X
  rw [←h]
  exact ⟨_, flow_cell (inducedFunctor X.X) sm W i, cell_leibniz _ _ sm _⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
