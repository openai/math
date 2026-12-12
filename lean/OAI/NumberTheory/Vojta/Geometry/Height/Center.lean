module

public import OAI.NumberTheory.Vojta.Geometry.Height.Ultrapoint
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilProperties
import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated

/-!
# Centers

Take an ultraproduct of number-field points, and the valuation ring
of elements bounded at the given sequence of places (in the adelic
sense: the bound must be 1 if the underlying rational place escapes).
Reducing a point across this valuation ring characterizes centers
and proves existence, uniqueness and a specialization criterion.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

public section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {ι : Type} (u : Ultrafilter ι) {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (v : ∀ i, Place (F i))

lemma exists_placeBound {f : Place K → ℝ} (hf : Function.HasFiniteSupport f) :
    ∃ C : PlaceBound, ∀ w, f w ≤ C w.base := by
  let g : Place K → PlaceBound := fun w => Finsupp.single w.base (f w)
  obtain ⟨C, hC⟩ := ((show (Function.support f).Finite from hf).image g).bddAbove
  refine ⟨C ⊔ 0, fun w => ?_⟩
  change f w ≤ max (C _) 0
  by_cases hw : f w = 0
  · rw [hw]
    exact le_max_right ..
  refine le_max_of_le_left ?_
  simpa [g] using hC (show g w ∈ _ from ⟨w, hw, rfl⟩) w.base

lemma exists_abv_placeBound (a : K) :
    ∃ C : PlaceBound, ∀ w : Place K, w.abv a ≤ Real.exp (C w.base) := by
  obtain ⟨C, hC⟩ := exists_placeBound (Place.hasFiniteSupport_log a)
  exact ⟨C, fun w => (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (hC w))⟩

private def upperSet : Set (Ultrafield u F) :=
  {a | ∃ b, Ultrafield.mk b = a ∧
    ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv (b i) ≤ Real.exp (C (v i).base)}

private lemma triangle (w : Place K) {a b : K} {M : ℝ}
    (ha : w.abv a ≤ Real.exp M) (hb : w.abv b ≤ Real.exp M) :
    w.abv (a + b) ≤ Real.exp (Finsupp.single none (Real.log 2) w.base + M) := by
  by_cases hw : w.IsInf
  · rw [show w.base = none from hw, Finsupp.single_eq_same, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), two_mul]
    exact (w.abv.add_le ..).trans (add_le_add ha hb)
  · rw [Finsupp.single_eq_of_ne (show w.base ≠ none from hw), zero_add]
    exact (w.isNonarchimedean hw ..).trans (max_le ha hb)

/-- Ring of adèlically bounded elements at the given ultrasequence of places. -/
def centerRing : ValuationSubring (Ultrafield u F) where
  carrier := upperSet u v
  zero_mem' := ⟨0, map_zero _, 0, Eventually.of_forall fun _ => by simp⟩
  one_mem' := ⟨1, map_one _, 0, Eventually.of_forall fun _ => by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, C, h⟩
    exact ⟨-a, map_neg .., C, by simpa using h⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, C, ha⟩ ⟨b, rfl, D, hb⟩
    refine ⟨a+b, map_add .., Finsupp.single none (Real.log 2) + (C ⊔ D), ?_⟩
    filter_upwards [ha, hb] with i ha hb
    exact triangle (v i)
      (ha.trans (Real.exp_le_exp.mpr (le_max_left ..)))
      (hb.trans (Real.exp_le_exp.mpr (le_max_right ..)))
  mul_mem' := by
    rintro _ _ ⟨a, rfl, C, ha⟩ ⟨b, rfl, D, hb⟩
    refine ⟨a*b, map_mul .., C+D, ?_⟩
    filter_upwards [ha, hb] with i ha hb
    rw [Finsupp.add_apply, Real.exp_add, Pi.mul_apply, map_mul]
    exact mul_le_mul ha hb ((v i).abv.nonneg _) (Real.exp_pos _).le
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective x
    have : ∀ᶠ i in u, (v i).abv (a i) ≤ 1 ∨ 1 ≤ (v i).abv (a i) :=
      Eventually.of_forall fun _ => le_total ..
    rcases Ultrafilter.eventually_or.mp this with h|h
    · exact Or.inl ⟨a, rfl, 0, by simpa using h⟩
    · refine Or.inr ⟨a⁻¹, Ultrafield.mk_inv a, 0, ?_⟩
      filter_upwards [h] with i hi
      simpa using inv_le_one_of_one_le₀ hi

lemma mk_mem_centerRing (a : ∀ i, F i) :
    Ultrafield.mk a ∈ centerRing u v ↔
      ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv (a i) ≤ Real.exp (C (v i).base) := by
  refine ⟨?_, fun h => ⟨a, rfl, h⟩⟩
  rintro ⟨b, e, C, hb⟩
  refine ⟨C, ?_⟩
  filter_upwards [Ultrafield.mk_eq_mk.mp e, hb] with i hi hi'
  rwa [← hi]

variable {u v}

lemma isUnit_centerRing {a : ∀ i, F i} {b : centerRing u v}
    (e : b.val = Ultrafield.mk a) :
    IsUnit b ↔ ∃ C : PlaceBound, ∀ᶠ i in u,
      Real.exp (-(C (v i).base)) ≤ (v i).abv (a i) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨d, hd⟩
    rcases d.property with ⟨c, ec, C, hc⟩
    have : Ultrafield.mk (u := u) (a * c) = Ultrafield.mk 1 := by
      rw [map_one, map_mul, ← e, ec]
      exact congrArg Subtype.val hd
    refine ⟨C, ?_⟩
    filter_upwards [hc, Ultrafield.mk_eq_mk.mp this] with i hi he
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      (1 : ℝ) = (v i).abv (a i) * (v i).abv (c i) := by
        rw [← map_mul, show a i * c i = 1 from he, map_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi ((v i).abv.nonneg _)
  · rintro ⟨C, h⟩
    have hb : b.val ≠ 0 := by
      rw [e, Ultrafield.mk_ne_zero]
      exact h.mono fun i hi => (v i).abv.pos_iff.mp ((Real.exp_pos _).trans_le hi)
    refine ⟨⟨b.val⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hb)⟩
    rw [e, ← Ultrafield.mk_inv, mk_mem_centerRing]
    refine ⟨C, ?_⟩
    filter_upwards [h] with i hi
    rw [Pi.inv_apply, map_inv₀, inv_le_comm₀ ((Real.exp_pos _).trans_le hi) (Real.exp_pos _),
      ← Real.exp_neg]
    exact hi

namespace IsUltrapoint

variable {x : ∀ i, X.pt (F i)} {a : X.pt (Ultrafield u F)}

lemma exists_extension (ha : IsUltrapoint u x a) (π : X ⟶ Sp K) [IsProper π] :
    ∃! y : X.pt (centerRing u v), y.map (centerRing u v).subtype = a := by
  refine extends_affine _ π a fun b => ?_
  rw [← Scheme.Hom.eval_spCoord, ha.eval (π.regAt_spCoord ..), mk_mem_centerRing]
  obtain ⟨C, hC⟩ := exists_abv_placeBound b
  refine ⟨C, Eventually.of_forall fun i => ?_⟩
  simpa using hC ((v i).comap (π.pt (x i)).toRingHom)

lemma isCenter_of_extension (ha : IsUltrapoint u x a)
    {y : X.pt (centerRing u v)} (hy : y.map (centerRing u v).subtype = a) :
    IsCenter u x v y.support := by
  have sp : a.support ⤳ y.support := by
    rw [← hy]
    exact y.specializes_support_map _
  have eq {s : X.Raw} (hs : X.RegAt y.support s) :
      (y.eval s).val = Ultrafield.mk (fun i => (x i).eval s) := by
    have hs' : X.RegAt a.support s :=
      (hs.eventually.filter_mono sp).self_of_nhds
    rw [← ha.eval hs', ← hy, Scheme.pt.eval_map_of_reg _ _ _ hs]
    rfl
  refine ⟨ha.support.mono_right sp, fun hs => ?_, fun hs => ?_⟩
  · rw [← mk_mem_centerRing, ← eq hs]
    exact Subtype.property _
  · rw [← isUnit_centerRing (eq hs), Scheme.pt.eval_def, isUnit_map_iff]

private lemma extension_aux (ha : IsUltrapoint u x a)
    {d : X} (hd : Tendsto (fun i => (x i).support) u (𝓝 d))
    (hb : ∀ {s : X.Raw} (_ : X.RegAt d s), ∃ C : PlaceBound,
      ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)) :
    ∃ y : X.pt (centerRing u v), y.map (centerRing u v).subtype = a ∧
      y.support ⤳ d ∧ (IsCenter u x v d → y.support = d) := by
  have sp := ha.specializes hd
  let f := a.evalOs.comp (X.generizationOs sp)
  have fac : (X.ptOs d).map f = a := by
    rw [← Scheme.pt.map_map, Scheme.ptOs_map_generizationOs, Scheme.pt.ptOs_map_evalOs]
  have eq {s : X.Raw} (hs : X.RegAt d s) :
      f (s d) = Ultrafield.mk (fun i => (x i).eval s) := by
    have hs' : X.RegAt a.support s := (hs.eventually.filter_mono sp).self_of_nhds
    rw [← ha.eval hs', ← fac, Scheme.pt.eval_map_of_reg, Scheme.pt.eval_ptOs]
    rwa [Scheme.pt.support_ptOs]
  let g := f.codRestrict (centerRing u v) (by
    intro b
    obtain ⟨s, hs, rfl⟩ := X.exists_regAt b
    rw [eq hs, mk_mem_centerRing]
    exact hb hs)
  refine ⟨(X.ptOs d).map g, ?_, ?_, fun h => ?_⟩
  · rw [Scheme.pt.map_map]
    exact fac
  · simpa using (X.ptOs d).specializes_support_map g
  · have : IsLocalHom g := by
      constructor
      intro b hb
      obtain ⟨s, hs, rfl⟩ := X.exists_regAt b
      exact (h.unit_iff hs).mpr ((isUnit_centerRing (b := g _) (eq hs)).mp hb)
    rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]

lemma isCenter_iff (ha : IsUltrapoint u x a) (c : X) :
    IsCenter u x v c ↔
      ∃ y : X.pt (centerRing u v), y.map (centerRing u v).subtype = a ∧ y.support = c := by
  constructor
  · intro h
    obtain ⟨y, hy, _, e⟩ := ha.extension_aux h.support h.upper
    exact ⟨y, hy, e h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ha.isCenter_of_extension hy

end IsUltrapoint

theorem centerSpec : CenterSpec where
  exists_center {K} _ _ {X} π _ {ι} u {F} _ _ x v := by
    have := QuasiCompact.compactSpace_of_compactSpace π
    have := quasiSeparatedSpace_of_quasiSeparated π
    obtain ⟨a, ha⟩ := exists_ultrapoint u x
    obtain ⟨y, hy⟩ := (ha.exists_extension (v := v) π).exists
    exact ⟨_, ha.isCenter_of_extension hy⟩
  specializes {X} _ {ι} {u} {F} _ _ {x} {v} {c d} hc hd hb := by
    obtain ⟨a, ha⟩ := exists_ultrapoint_of_tendsto u hd
    obtain ⟨y, hy, rfl⟩ := (ha.isCenter_iff _).mp hc
    obtain ⟨z, hz, sp, _⟩ := ha.extension_aux hd hb
    rwa [pt_unique (centerRing u v).subtype Subtype.val_injective (hy.trans hz.symm)]

end OAI.NumberTheory.Vojta.Geometry
