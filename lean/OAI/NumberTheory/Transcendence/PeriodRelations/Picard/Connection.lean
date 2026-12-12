module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections
public import OAI.NumberTheory.Transcendence.Geo.Analytic.SmoothBridge
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormOfHol
public import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple

/-!
# Curvature compatibility via a connection cochain

First, an abstract Godement chase. Given exponential-type
`0 → A → B → C → 0` and nonnegative complex T, suppose maps

```
  A --> B -----> C
        | β      | γ
        v        v
       T⁰ --d--> T¹
```

compatible with an augmentation A → T. For c a 1-cocycle
of C and P a 0-cochain in T¹ satisfying

```
    δP = γ(c),
    dP = η
```

for some closed section η of T², we prove the hypercohomology
class of η agrees with the image of −conn[c] (minus on purpose!
connecting via differentiate-lift).

Then apply to C = holomorphic units and γ = normalized dlog.
Given a metric whose curvature form is η (normalization i/(2π)),
construct P as a connection only slightly unusual: instead of
a family of forms on an open cover, it's a single Godement cochain.
In our convention of discontinuous global framing it's given
locally in terms of a holomorphic frame f by

```
  (2πi)⁻¹ (∂w + dlog f)
```

where w is the local weight (minus log norm squared of f);
dlog f interpreted pointwise on raw stalks. Independent of frame by
the usual gauge transformation computation. Thus η represents minus
the exponential boundary of the frame cocycle, giving compatibility
of c₁ with curvature.

Applications: `FSClass` and `AmpleCriterion`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard

section Chase
variable {S : Site} {A B C : AbSh S} {T : CxSh S}
  {i : A.Hom B} {p : B.Hom C}

theorem h01 : (0:ℤ) + 1 = 1 := rfl
theorem h12 : (1:ℤ) + 1 = 2 := rfl

open CxSh
private theorem h10 : ↑(1:ℕ) + (0:ℤ) = 1 := rfl
private theorem h20 : ↑(2:ℕ) + (0:ℤ) = 2 := rfl

private theorem total_ext (hn : T.IsGE 0) {x y : T.Rsections.E 2}
    (f : T.front 2 x = T.front 2 y) (s : T.side h12 x = T.side h12 y)
    (c : T.projCol _ 2 h20 x = T.projCol _ 2 h20 y) : x = y := by
  apply T.projCol_ext
  intro n j e
  match n with
  | 0 =>
    obtain rfl : j = 2 := by omega
    exact (T.term 2).read0_bijective.1 f
  | 1 =>
    obtain rfl : j = 1 := by omega
    exact (T.term 1).read1_bijective.1 s
  | 2 =>
    obtain rfl : j = 0 := by omega
    exact c
  | n+3 => exact (hn.cell_subsingleton _ (by omega) _).allEq ..

private theorem chase_col (hn : T.IsGE 0)
    (a : (A.single 0).Hom T) (β : B.Hom (T.term 0))
    (ha : a.term 0 = (β.comp i).comp (A.asSingle 0).val)
    (b : (B.single 0).Rsections.E 1) (z : (A.single 0).Rsections.E 2)
    (hb : (i.single 0).rg.f 2 z = (B.single 0).Rsections.d h12 b)
    (y : T.Rsections.E 1)
    (hs : T.side h01 y = β.d1 ((B.asSingle 0).low1 h01 b)) :
    T.projCol _ 2 h20 (a.rg.f 2 z) =
      T.projCol _ 2 h20 (T.Rsections.d h12 y) := by
  have cp : T.projCol _ 1 h10 y = β.cell _ 1 ((B.asSingle 0).col _ 1 h10 b) := by
    apply (T.term 0).read1_bijective.1
    rw [AbSh.Hom.read1_cell]
    exact hs
  change ((i.single 0).onCochains _).f 2 z = _ at hb
  rw [hn.projCol_succ_d_base _ 1 h10, cp, AbSh.Hom.δ_cell,
    ← (B.asSingle 0).col_d _ h10 h12, ← hb, AbSh.asSingle_col_hom,
    Hom.rg, Hom.projCol_onCochains, ha,
    AbSh.Hom.comp_cell, AbSh.Hom.comp_cell]
  rfl

theorem chase (hn : T.IsGE 0) (s : AbSh.ShortExact i p)
    (a : (A.single 0).Hom T) (β : B.Hom (T.term 0)) (γ : C.Hom (T.term 1))
    (ha : a.term 0 = (β.comp i).comp (A.asSingle 0).val)
    (hd : (T.d h01).comp β = γ.comp p)
    (c : C.D1) (hc : C.δ1 c = 0)
    (η : T.globalCx.E 2) (hη : T.globalCx.Cycle η)
    (P : (T.term 1).D0)
    (hδ : (T.term 1).δ0 P = γ.d1 c)
    (hP : T.front 2 (T.intoRsections.f 2 η) = (T.d h12).d0 P) :
    a.rg.H 2 (-s.conn h12 (C.clLow c)) =
      T.intoRsections.H 2 (T.globalCx.cl η) := by
  obtain ⟨c,rfl⟩ := ((C.asSingle 0).low1 h01).surjective c
  have cyc := ((C.asSingle 0).cycle_iff_low1 h01 c).mpr hc
  obtain ⟨b,z,rfl,hb⟩ := (s.single 0).rg.lift_cycle h12 cyc
  rw [map_neg, AbSh.clLow, AddEquiv.symm_apply_apply]
  have ez := (s.single 0).rg.δ_cl h12 hb
  have hz := (s.single 0).rg.cycle_of_lift h12 hb
  rw [show s.conn h12 _ = _ from ez, Cx.Hom.H_cl _ hz, Cx.Hom.H_cl _ hη]
  obtain ⟨y,hf,hs⟩ := T.exists_front_side h01 P (β.d1 ((B.asSingle 0).low1 h01 b))
  suffices e : T.intoRsections.f 2 η + a.rg.f 2 z = T.Rsections.d h12 y by
    symm
    rw [eq_neg_iff_add_eq_zero, ← Cx.cl_add (hη.map T.intoRsections) (hz.map a.rg),
      e, Cx.cl_d]
  apply total_ext hn
  · rw [map_add, Hom.front_rg, (A.asSingle 0).front_off (by decide), map_zero, add_zero,
      front_d, hf, hP]
  · have hz' : (A.single 0).side h12 z = 0 := by
      rw [side, AddMonoidHom.comp_apply, ← map_zero ((A.single 0).term 1).read1]
      exact congrArg _ ((((A.single 0).term 1).cell_subsingleton
        (fun p => (A.asSingle 0).off p _ (by decide)) _ _).allEq ..)
    rw [map_add, Hom.side_rg, hz', map_zero, add_zero, side_into,
      side_d _ h01, hs, hf, hδ,
      (B.asSingle 0).low1_hom _ _ _ (AbSh.asSingle_hom p 0),
      ← AbSh.Hom.comp_d1, ← hd, AbSh.Hom.comp_d1, sub_self]
  · rw [map_add, intoRsections, projCol_succ_into (n := 1), zero_add]
    exact chase_col hn a β ha b z hb y hs

theorem descend (s : AbSh.ShortExact i p) {D : AbSh S}
    (f : B.Hom D) (h : ∀ x t, f.app x (i.app x t) = 0) :
    ∃ g : C.Hom D, ∀ x b, g.app x (p.app x b) = f.app x b := by
  have ker x : (p.app x).ker ≤ (f.app x).ker := by
    intro b hb
    obtain ⟨t,rfl⟩ := (s.exact x b).mp hb
    exact h x t
  let g x := (p.app x).liftOfSurjective (s.surj x) ⟨_, ker x⟩
  have e x b : g x (p.app x b) = f.app x b :=
    (p.app x).liftOfRightInverse_comp_apply ..
  refine ⟨⟨g, p.map.of_surjective s.surj ?_⟩, e⟩
  simp only [e]
  exact f.map

end Chase

namespace Conn
open Analytic Form
open Filter Topology

variable (X : Type) [TopologicalSpace X] [Plots X]

abbrev T := (sh X).cx

def inc : (HolSheaf X).toAbSh.Hom ((T X).term 0) where
  app x :=
    { toFun := fun a => ⟨ofHolOs x a, ofHolOs_mem a⟩
      map_zero' := GA.Piece.ext (map_zero _)
      map_add' := fun _ _ => GA.Piece.ext (map_add ..) }
  map := fun _ _ h => map_ofHolOs h

theorem exists_logDiff :
    ∃ γ : (HolSheaf X).unitsAb.Hom ((T X).term 1),
      ∀ x b, γ.app x ((expHom (HolSheaf X)).app x b) =
        (((T X).d h01).comp (inc X)).app x b := by
  refine descend (expExact _) _ fun x n => GA.Piece.ext ?_
  change (stalk x).d (ofHolOs x (↑(show ℤ from n))) = 0
  rw [map_intCast, ← zsmul_one, map_zsmul, CDGA.d_one, smul_zero]

/-- Normalized logarithmic differential, characterized on exponentials. -/
def logDiff := (exists_logDiff X).choose

theorem logDiff_exp (x : X) (b : HolOs x) :
    ((logDiff X).app x (stalkExp b)).val =
      (stalk x).d (ofHolOs x b) :=
  congrArg GA.Piece.val ((exists_logDiff X).choose_spec x b)

theorem d_logDiff (x : X) (u : (HolSheaf X).unitsAb.stalk x) :
    (stalk x).d ((logDiff X).app x u).val = 0 := by
  obtain ⟨b, hb⟩ := (expExact _).surj x u
  rw [← hb]
  exact (congrArg _ (logDiff_exp X x b)).trans (CDGA.d_d ..)

open TopologicalSpace

variable {X} {x : X} {L : HolLine X}
  {u v : (HolSheaf X).Rawˣ} {U V : Opens X}

theorem local_log (hu : (HolSheaf X).RegAt x u) :
    ∃ f : X → ℂ, HolAt f x ∧ stalkExp (holGerm x f) = frameZero _ u x ∧
      ∀ᶠ y in 𝓝 x, en (f y) = vals u.val y := by
  obtain ⟨b,e⟩ := (expExact _).surj x (frameZero (HolSheaf X) u x)
  obtain ⟨t, ht, rfl⟩ := (HolSheaf X).exists_regAt b
  obtain ⟨h,g⟩ := HolSheaf.regAt_values ht
  refine ⟨_, h, ?_, ?_⟩
  · exact (congrArg stalkExp g).trans e
  have hu' : (HolSheaf X).unitsAb.sheets.RegAt x (frameZero _ u) := hu
  filter_upwards [((expHom _).map.regAt ht).eventuallyEq hu' e] with y hy
  refine (value_unary (en_analytic _)).symm.trans ?_
  exact congrArg (fun a : Additive (HolSheaf X y)ˣ => HolRing.value a.toMul.val) hy

open scoped ComplexConjugate

private theorem metric_diff {a b z : ℂ} (ha : a ≠ 0) (e : en z = a⁻¹ * b) (r : ℝ) :
    ((r - Real.log (‖a‖ ^ 2) : ℝ) : ℂ) - ((r - Real.log (‖b‖ ^ 2) : ℝ) : ℂ) =
      period * z + conj (period * z) := by
  have eb : b = a * en z := by rw [e, mul_inv_cancel_left₀ ha]
  rw [Complex.add_conj, eb, norm_mul, mul_pow, Real.log_mul
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (en_ne_zero _))),
    en, Complex.norm_exp, Real.log_pow (Real.exp _), Real.log_exp, mul_comm period z,
    ← Complex.ofReal_sub]
  congr 1
  push_cast
  ring

variable [CManifold X]

def Weight (φ : X → ℝ) (u : (HolSheaf X).Rawˣ) (w : Form X U) : Prop :=
  w.HasDeg 0 ∧ ∀ y ∈ U, w.value y = ↑(φ y - Real.log (‖vals u.val y‖ ^ 2))

def connForm (w : Form X U) : Form X U :=
  period⁻¹ • del w

theorem d_connForm (w : Form X U) : d (connForm w) = Kodaira.ddbar w := by
  rw [connForm, map_smul, ← del_add_dbar, del_del, zero_add, dbar_del,
    smul_neg, ← neg_smul, Kodaira.ddbar]
  congr 1
  rw [period, mul_inv_rev, Complex.inv_I]
  ring

theorem connForm_change (hu : L.RegAt x u) (hv : L.RegAt x v) (hU : x ∈ U) (hV : x ∈ V)
    {φ : X → ℝ} {w : Form X U} {z : Form X V} (hw : Weight φ u w) (hz : Weight φ v z) :
    germ hU (connForm w) - germ hV (connForm z) =
      ((logDiff X).app x (frameZero _ (u⁻¹ * v) x)).val := by
  obtain ⟨f,hf,ef,g⟩ := local_log (u := u⁻¹ * v) (hu.frame_iff.mp hv)
  obtain ⟨W,hx,h⟩ := TopSite.exists_open_forall <|
    g.and (hf.eventually.and ((TopSite.eventually_mem hU).and (TopSite.eventually_mem hV)))
  have i : W ≤ U := fun y hy => (h y hy).2.2.1
  have j : W ≤ V := fun y hy => (h y hy).2.2.2
  have hol : HolOn f W := fun y hy => (h y hy).2.1
  let r := ofFun f hol.smoothOn
  have deg : (period • r).HasDeg 0 := (hasDeg_ofFun _).smul _
  have e : restr i w - restr j z = period • r + bar (period • r) := by
    refine ((hw.1.restr _).sub (hz.1.restr _)).ext (deg.add deg.bar) fun y hy => ?_
    rw [value_sub, value_restr _ _ hy, value_restr _ _ hy, hw.2 y (i hy), hz.2 y (j hy),
      value_add, value_bar, value_smul, value_ofFun hy]
    apply metric_diff (vals_ne u y)
    rw [(h y hy).1, Units.val_mul, map_mul, vals_inv]
    rfl
  rw [← ef, logDiff_exp, ofHolOs_holGerm hx hol, ← germ_d,
    ← germ_restr i hx, ← germ_restr j hx, ← map_sub]
  congr 1
  rw [connForm, connForm, map_smul, map_smul, ← del_restr, ← del_restr,
    ← smul_sub, ← map_sub, e, map_add, del_bar, map_smul, map_smul, dbar_ofFun hol,
    smul_zero, map_zero, add_zero, inv_smul_smul₀ period_ne, del_ofFun hol]

private theorem exists_germ {φ : X → ℝ} {η : Form X}
    (h : (frames L).Represents φ η) (x : X) :
    ∃ p : ((T X).term 1).stalk x, (stalk x).d p.val = η.raw x ∧
      ∀ (U : Opens X) (hx : x ∈ U) (u : (HolSheaf X).Rawˣ) (_ : L.RegAt x u)
        (w : Form X U), Weight φ u w →
        p.val - ((logDiff X).app x (frameZero _ u x)).val = germ hx (connForm w) := by
  obtain ⟨v,hv⟩ := L.exists_frame x
  obtain ⟨V,z,hx,hdeg,hz,e⟩ := h x _ ⟨v,hv,rfl⟩
  let q : ((T X).term 1).stalk x :=
    ⟨germ hx (connForm z), (hdeg.del.smul _).germ _⟩
  refine ⟨q + (logDiff X).app x (frameZero _ v x), ?_, ?_⟩
  · rw [GA.Piece.val_add, map_add, d_logDiff, add_zero]
    change (stalk x).d (germ hx _) = _
    rw [← germ_d, d_connForm, e, germ_restr, raw_top]
  · intro U hx' u hu w hw
    have t := connForm_change hu hv hx' hx hw (show Weight φ v z from ⟨hdeg,hz⟩)
    rw [frameZero_inv_mul, Pi.sub_apply, map_sub, GA.Piece.val_sub] at t
    rw [GA.Piece.val_add, add_sub_assoc, ← t]
    exact add_sub_cancel _ _

/-- Connection cochain. -/
theorem exists_connection {η : Form X} (h : (frames L).HasMetric η) :
    ∃ P : ((T X).term 1).D0,
      ((T X).term 1).δ0 P = (logDiff X).d1 (frameCo L) ∧
      ∀ x, (stalk x).d (P x).val = η.raw x := by
  obtain ⟨φ,h⟩ := h
  choose P dP e using exists_germ h
  refine ⟨P, ?_, dP⟩
  funext x
  obtain ⟨u,hu⟩ := L.exists_frame x
  obtain ⟨U,w,hx,hd,hw,_⟩ := h x _ ⟨u,hu,rfl⟩
  have reg : ((T X).term 1).sheets.RegAt x (P - (logDiff X).d0 (frameZero _ u)) := by
    change (sh X).sheets.RegAt x _
    apply (regOn_raw (connForm w) hx).congr
    filter_upwards [TopSite.eventually_mem hx, hu.eventually] with y hy hyv
    rw [raw_of_mem _ hy, ← e y U hy u hyv w ⟨hd, hw⟩]
    rfl
  rw [← δ0_eq_zero, map_sub, Pi.sub_apply, sub_eq_zero, AbSh.Hom.δ0_d0] at reg
  exact reg.trans (congrArg ((logDiff X).sky.app x) (frame_criterion.mp hu))

end Conn

open Analytic Betti

/-- The coefficient map (also switches single of constant to constant of single). -/
def complexPost (X : Type) [TopologicalSpace X] :
    ((AbSh.const (TopSite X) ℤ).single 0).Hom (CxSh.const (TopSite X) (Cx.single 0 ℂ)) :=
  ((Coeffs.Hom.const topSites (Cx.single.map 0 (Int.castAddHom ℂ))).app (TopCat.of X)).comp
    (AbSh.single.toConst _ 0 ℤ)

theorem complexPost_zig {X : Type} [TopologicalSpace X] (hx : BettiRegular X) (i : ℤ)
    (c : (AbSh.const (TopSite X) ℤ).H i) :
    ClassZig (extendH ℤ ℂ X i (abBet X ℤ i c)) ((complexPost X).rg.H i c) := by
  rw [complexPost, CxSh.Hom.rg_comp, Cx.Hom.comp_H]
  exact (zig_abBet ℤ i hx c).post (Int.castAddHom ℂ)

namespace Conn
open Form

variable (X : Type) [TopologicalSpace X] [Plots X]

def integralConst : ((AbSh.const (TopSite X) ℤ).single 0).Hom (T X) :=
  (shConst X).single.comp (complexPost X)

theorem integralConst_term :
    (integralConst X).term 0 =
      ((inc X).comp (intHom (HolSheaf X))).comp ((AbSh.const _ ℤ).asSingle 0).val := by
  refine AbSh.Hom.ext (funext fun x => AddMonoidHom.ext fun a => GA.Piece.ext ?_)
  let n : ℤ := a.val
  change ((shConst X).app x (n:ℂ)).val.val = ofHolOs x (n : HolOs x)
  rw [map_intCast, map_intCast]
  rfl

variable {X} [CManifold X] {L : HolLine X} {η : Form X}

/-- The de Rham result. -/
theorem deRham (hdeg : η.HasDeg 2) (hη : d η = 0) (h : (frames L).HasMetric η) :
    (integralConst X).rg.H 2 (c1Ab L) =
      (into X).H 2 (cls 2 η) := by
  rw [into, Cx.Hom.comp_H, AddMonoidHom.comp_apply, cls,
    Cx.Hom.H_cl _ (cycle_term _ hη)]
  obtain ⟨P, hδ, hP⟩ := exists_connection h
  have hn : (T X).IsGE 0 := fun x => (stalk x).isGE_zero stalk_nonneg
  refine chase hn (expExact _) _ (inc X) (logDiff X) (integralConst_term X) ?_
    (frameCo L) (δ1_frameCo L) _ ((cycle_term _ hη).map _) P hδ ?_
  · exact AbSh.Hom.ext (funext fun x => AddMonoidHom.ext fun b =>
      ((exists_logDiff X).choose_spec x b).symm)
  · rw [CxSh.front_into]
    funext x
    apply GA.Piece.ext
    rw [show ((T X).d h12 |>.d0 P x).val = η.raw x from hP x]
    exact (topGerm_val (term 2 η) x).trans (by rw [hdeg.val_term])

theorem curvature_represents [TopologicalSpace.MetrizableSpace X] [SmoothResolution]
    (hx : BettiRegular X) (hdeg : η.HasDeg 2) (hη : d η = 0) (h : (frames L).HasMetric η) :
    Represents η (c1Hol L) := by
  rw [Represents, ← integration_cls _ hη]
  apply (integration_classZig (complexPost_zig hx 2 (c1Ab L)) _).mp
  rw [← deRham hdeg hη h, integralConst, CxSh.Hom.rg_comp, Cx.Hom.comp_H]
  rfl

end Conn

open CategoryTheory Limits AlgebraicGeometry
open Analytic.Kahler Kodaira

attribute [local instance] IsProjective.isProper CManifold.metrizableSpace_of_lindelof

theorem FSClass.of_hypotheses [AnRegular] [SmoothResolution] : FSClass where
  represents := by
    intro S X _ s ι _ i _ ω hω
    have : IsProjective X.π := ⟨_, inferInstance, i, inferInstance⟩
    let k := kform X s i ω
    exact Conn.curvature_represents (X.bettiRegular s) k.deg k.closed (FS_properties X s i hω).2

theorem AmpleCriterion.of_hypotheses [AnRegular] [SmoothResolution] [QC.GAGA]
    (K : Kodaira.Results) : AmpleCriterion where
  veryAmple := by
    intro k _ X _ s ι _ i _ ω hω C bound L η hη above rep
    have : IsProjective X.π := ⟨_, inferInstance, i, inferInstance⟩
    let H := i.lineMap (PSpace.O1 _)
    let A := X.holLine s L
    obtain ⟨η',curv',met'⟩ := K.metric (frames A)
    have comp := Conn.curvature_represents (X.bettiRegular s) curv'.type.deg curv'.closed met'
    have met := K.prescribe (kform X s i ω) _ η' η curv' met' hη (comp.trans rep.symm)
    obtain ⟨isol, refmet⟩ := FS_properties X s i hω
    have gen := generated_twist (bound _ _ isol refmet η hη met above)
    rw [zpow_neg, zpow_one] at gen
    have := QuasiCompact.compactSpace_of_compactSpace X.π
    have vh : H.IsVeryAmple X.π := ⟨_, inferInstance, i, inferInstance, .refl _⟩
    rw [← mul_div_cancel H L]
    exact vh.mul_globallyGenerated (gen_descent X s (by rw [map_div]; exact gen))

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
