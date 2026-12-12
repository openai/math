module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveResidues
import OAI.NumberTheory.Vojta.Geometry.Numerical.StalkwiseGluing
import OAI.NumberTheory.Transcendence.Geo.Log.Admissible
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-!
# Chern classes and numerical equivalence

For each line bundle take `dlog` of local frames, representing a cohomology
class in H¹ of the cotangent sheaf. Any linear relation over the base field
on those classes restricts on each test curve and, taking residues,
yields a relation on degrees. Thus in characteristic zero, classes independent
in N¹ give independent cohomology classes. This proves finite dimensionality
by projectivity and coherence.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.NumericalDimension

open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open LineBundle Numerical
open scoped Curve

variable {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)

abbrev fam : LogFam (.units (Sp k)) := ⟨.units X, LogSch.unitsMap π⟩
abbrev cot : ModSh X.𝒪 := (fam π).diff.omega
abbrev D (x : X) : Diff (Prelog.units (X.Os x)) := (fam π).diff.stalk x

lemma fp [IsProjective π] : (cot π).FP := by
  have := IsProjective.isProper π
  have : LocallyOfFiniteType (fam π).π.hom := inferInstanceAs (LocallyOfFiniteType π)
  have : IsLocallyNoetherian (fam π).X := LocallyOfFiniteType.isLocallyNoetherian π
  have : (fam π).Admissible := Or.inl (LogSch.unitsMap_strict π)
  exact this.omega_fp

def d (a : X.Raw) : (cot π).Raw := fun x => (D π x).dx (a x)

lemma d_reg {x : X} {a : X.Raw} (h : X.𝒪.RegAt x a) : (cot π).RegAt x (d π a) :=
  (fam π).diff.map_dx.regAt h

def dl (a : X.Rawˣ) : (cot π).Raw := (a⁻¹ : X.Rawˣ).val • d π a

lemma dl_mul (a b : X.Rawˣ) : dl π (a*b) = dl π a + dl π b := by
  have u : d π (a*b : X.Rawˣ) = a.val • d π b + b.val • d π a :=
    funext fun x => (D π x).dx_mul _ _
  rw [dl, u, smul_add, ← mul_smul, ← mul_smul, mul_inv_rev, Units.val_mul,
    mul_assoc, Units.inv_mul, mul_one, mul_comm b⁻¹.val, mul_assoc, Units.inv_mul, mul_one,
    add_comm]
  rfl

def fr (L : X.Line) (x : X) := (L.exists_frame x).choose

lemma fr_reg (L : X.Line) (x : X) : L.RegAt x (fr L x) := (L.exists_frame x).choose_spec

def ch (L : X.Line) (x : X) : (cot π).Raw := dl π (fr L x)

lemma ch_coh (L : X.Line) (x : X) :
    ∀ᶠ y in 𝓝 x, (cot π).RegAt y (ch π L x - ch π L y) := by
  filter_upwards [(fr_reg L x).eventually] with y hy
  let u := (fr L y)⁻¹ * fr L x
  have h : X.𝒪.RegAt y u := (fr_reg L y).frame_iff.mp hy
  rw [ch, ch, show fr L x = fr L y * u from (mul_inv_cancel_left ..).symm,
    dl_mul, add_sub_cancel_left]
  exact h.units_inv.smul (d_reg π h)

lemma scalar (y : Sp k) (a : (Sp k).Os y) : ∃ c : k, Sp.raw c y = a := by
  obtain ⟨s, h, e⟩ := (Sp k).𝒪.exists_regAt a
  obtain ⟨c, rfl⟩ := Sp.exists_raw s
    (fun z _ => by rw [Subsingleton.elim z y]; exact (Sp k).regAt_𝒪.mp h)
  exact ⟨c, e⟩

abbrev pre (x : X) := (fam π).π.log.stalk x

lemma strict (x : X) : (pre π x).IsStrict := LogSch.unitsMap_strict π x

@[elab_as_elim]
lemma diff_ind {x : X} {P : cot π x → Prop} (w : cot π x)
    (dx : ∀ a, P ((D π x).dx a))
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (c : X.𝒪 x) a, P a → P (c • a)) :
    P w := by
  obtain ⟨u, rfl⟩ := (Diff.rel_ordinary_bijective (strict π x)).2 w
  refine Diff.triv_induction u ?_ ?_ ?_
  · intro a; rw [Diff.Allows.omegaMap_dx]; exact dx a
  · intro u v hu hv; rw [map_add]; exact add _ _ hu hv
  · intro c u hu; rw [LinearMap.map_smulₛₗ]; exact smul _ _ hu

section Restrict

variable (C : Curve k) (j : C.C ⟶ X)

def ev : X.Raw →+* C.C.Fn := C.C.atGen.comp j.rawMap

def ξ := j (genericPoint C.C)

def bar : X.Os (ξ C j) →+* C.C.Fn := j.mapOs _

variable (hj : j ≫ π = C.π)
include hj

lemma ev_scalar (c : k) :
    ev C j (π.spCoord c) = algebraMap k C.C.Fn c := by
  change C.C.atGen (j.rawMap _) = _
  rw [← j.comp_spCoord, hj]; rfl

lemma lift_exists :
    ∃ u : cot π (ξ C j) →ₛₗ[bar C j] C.Forms,
      ∀ a, u ((D π _).dx a) = KaehlerDifferential.D k _ (bar C j a) := by
  have h : (Diff.rel (pre π (ξ C j))).IsOrd (bar C j)
      (fun a => KaehlerDifferential.D k _ (bar C j a)) := by
    constructor
    · intros; rw [map_add, map_add]
    · intros; rw [map_mul, Derivation.leibniz]
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := scalar _ a
      change KaehlerDifferential.D k _ (ev C j (π.spCoord c)) = _
      rw [ev_scalar π C j hj, Derivation.map_algebraMap]
    · intro _ _ _ _ h; exact h.elim
  obtain ⟨τ, hτ⟩ := h.rel_lift (strict π _)
  exact ⟨hτ.lift, hτ.lift_dx⟩

def υ : (cot π).Raw →+ C.Forms where
  toFun w := (lift_exists π C j hj).choose (w _)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

local notation "U" => υ π C j hj

lemma υ_smul (a : X.Raw) (w) : U (a • w) = ev C j a • U w :=
  (lift_exists π C j hj).choose.map_smulₛₗ _ _

lemma υ_d (a : X.Raw) : U (d π a) = KaehlerDifferential.D k _ (ev C j a) :=
  (lift_exists π C j hj).choose_spec _

lemma υ_dl (a : X.Rawˣ) : U (dl π a) = C.dlog (ev C j a) := by
  rw [dl, υ_smul, υ_d, Curve.dlog]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, Units.inv_mul, map_one]

variable [IsAlgClosed k]

omit hj in
lemma ev_reg {y : C.C} {a} (ha : X.𝒪.RegAt (j y) a) :
    ev C j a ∈ Set.range (C.loc y).j :=
  ⟨_, ((X.regAt_𝒪.mp ha).map j y).toFn⟩

lemma res_υ (y : C.C) (w) (hw : (cot π).RegAt (j y) w) :
    C.res y (U w) = 0 := by
  have rep (m : cot π (j y)) : ∃ v, (cot π).RegAt (j y) v ∧ v (j y) = m ∧
      ∀ a : X.Raw, X.𝒪.RegAt (j y) a → C.res y (U (a • v)) = 0 := by
    induction m using diff_ind with
    | dx b =>
      obtain ⟨s, h, rfl⟩ := X.𝒪.exists_regAt b
      refine ⟨d π s, d_reg π h, rfl, fun a ha => ?_⟩
      rw [υ_smul, υ_d]
      exact (C.loc y).res_of_regular (ev_reg C j ha) (ev_reg C j h)
    | add m n hm hn =>
      obtain ⟨s, h, rfl, e⟩ := hm
      obtain ⟨t, g, rfl, f⟩ := hn
      refine ⟨s+t, h.add g, rfl, fun a ha => ?_⟩
      rw [smul_add, map_add, map_add, e a ha, f a ha, add_zero]
    | smul c m hm =>
      obtain ⟨s, h, rfl, e⟩ := hm
      obtain ⟨b, hb, rfl⟩ := X.𝒪.exists_regAt c
      refine ⟨b • s, hb.smul h, rfl, fun a ha => ?_⟩
      rw [← mul_smul]
      exact e _ (ha.mul hb)
  obtain ⟨v, h, e, hv⟩ := rep (w (j y))
  have sp : ξ C j ⤳ j y := (genericPoint_specializes y).map j.continuous
  have he := (hw.eventuallyEq h e.symm).filter_mono sp
  have : U w = U v := congrArg (lift_exists π C j hj).choose he.self_of_nhds
  rw [this]
  simpa using hv 1 (X.𝒪.regAt_one _)

lemma υ_ch (L : X.Line) (y : C.C) :
    C.res y (U (ch π L (j y))) = - C.weight (j.lineMap L) y := by
  rw [ch, υ_dl]
  apply C.weight_frame ((fr_reg L _).pull j y)
  exact ((fr L _).isUnit.map j.rawMap).map (Pi.evalRingHom _ y)

omit [IsAlgClosed k] in
lemma υ_scalar (c : k) (w) :
    U (π.spCoord c • w) = c • U w := by
  rw [υ_smul, ev_scalar π C j hj, IsScalarTower.algebraMap_smul]

lemma relation (deg : ∀ L : C.C.Line, IsDegree L (degree L))
    {I : Type*} (L : I → X.Line) (t : Finset I) (c : I → k) (w : (cot π).Raw)
    (hw : ∀ x, (cot π).RegAt x ((∑ i ∈ t, π.spCoord (c i) • ch π (L i) x) - w)) :
    ∑ i ∈ t, c i * degree (j.lineMap (L i)) = 0 := by
  let M i := j.lineMap (L i)
  have : ∀ᶠ s : Finset C.C in atTop, ∀ i ∈ t,
      ∑ y ∈ s, C.weight (M i) y = degree (M i) :=
    (eventually_all_finset _).mpr fun i _ => C.weight_degree _ (deg _)
  obtain ⟨s, h, e⟩ := (this.and (C.residue (U w))).exists
  calc
    _ = ∑ i ∈ t, ∑ y ∈ s, c i * C.weight (M i) y :=
      Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, h i hi]
    _ = ∑ y ∈ s, - C.res y (U w) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have z := res_υ π C j hj y _ (hw _)
      simp only [map_sub, sub_eq_zero, map_sum, υ_scalar, map_smul, υ_ch, smul_neg,
        Finset.sum_neg_distrib] at z
      rw [← z, neg_neg]; rfl
    _ = 0 := by rw [Finset.sum_neg_distrib, e, neg_zero]

end Restrict

variable [IsAlgClosed k] [CharZero k] [IsProjective π]

include π in
public theorem finite_aux (deg : ∀ C : Curve k, ∀ L : C.C.Line, IsDegree L (degree L)) :
    FiniteDimensional ℝ (NOne X) := by
  obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent ℝ (Set.range (degrees (X := X)))
  choose L hL using fun i : b => sub i.property
  suffices Finite b by
    rw [NOne, ← sp]
    exact FiniteDimensional.span_of_finite _ (Set.toFinite b)
  let := (cot π).scalar π.spSections
  refine finite_of_independent (cot π) π.spSections
    ((QC.finite_projective π (fp π)).finite 1) (fun i => ch π (L i)) (fun i => ch_coh π _) ?_
  intro t c w hw i hi
  let := (Rat.castHom k).toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun f => ?_
  suffices (f (c i) : ℝ) = 0 by exact_mod_cast this
  refine linearIndependent_iff'.mp li t (fun j => f (c j)) ?_ i hi
  funext Z
  rw [Finset.sum_apply]
  simp only [← hL, Pi.smul_apply, degrees, smul_eq_mul, Pi.zero_apply]
  have := Z.integral
  have := Z.closed
  have := IsProjective.of_isClosedImmersion Z.i
  let C : Curve k := { C := Z.C, π := Z.i ≫ π, dim := Z.dim }
  let d j := degree (Z.i.lineMap (L j))
  have rel : ∑ j ∈ t, c j * d j = 0 :=
    relation π C Z.i rfl (deg C) L t c w hw
  have q : ∑ j ∈ t, f (c j) * d j = 0 := by
    rw [← map_zero f, ← rel, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, mul_comm (c j), ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
  exact_mod_cast q

end OAI.NumberTheory.Vojta.Geometry.NumericalDimension
