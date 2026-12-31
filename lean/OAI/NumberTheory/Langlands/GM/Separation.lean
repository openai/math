module

public import OAI.NumberTheory.Langlands.GM.Reflection
import OAI.NumberTheory.Langlands.Generated
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Separation by characters

Haar-average a coefficient over a unitary orbit. Stone–Weierstrass plus
reflection on a pair of compact orbits carrying semisimple elements.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open LAG Set MeasureTheory Module

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Subgroup (Gl n ℂ)}

@[expose] public def SameChar (x y : G) : Prop :=
  ∀ X : FRep ℂ G, X.Algebraic → X.char x = X.char y

section Mean

local instance : MeasurableSpace (coreK G) := borel _
local instance : BorelSpace (coreK G) := ⟨rfl⟩

variable [CompactSpace (coreK G)]

def atConj (x : G) (k : coreK G) := k.val * x * k.val⁻¹

omit [CompactSpace (coreK G)] in
lemma continuous_atConj (x : G) : Continuous (atConj x) := by
  unfold atConj
  fun_prop

lemma intAt (x : G) {f : G → ℂ} (hf : Continuous f) :
    Integrable (fun k => f (atConj x k)) Measure.haar :=
  integrableOn_univ.mp
    ((hf.comp (continuous_atConj x)).continuousOn.integrableOn_compact isCompact_univ)

def mean (x : G) (f : G → ℂ) : ℂ :=
  ∫ k, f (atConj x k) ∂Measure.haar

lemma mean_add (x : G) {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g) :
    mean x (f + g) = mean x f + mean x g :=
  integral_add (intAt x hf) (intAt x hg)

lemma mean_shift (x : G) (f : G → ℂ) (k : coreK G) :
    mean x (fun g => f (atConj g k)) = mean x f := by
  unfold mean
  rw [← integral_mul_left_eq_self (fun k => f (atConj x k)) k]
  simp only [atConj,Subgroup.coe_mul,mul_inv_rev,mul_assoc]

lemma mean_scalar (p : Placed G) {X : FRep ℂ G}
    (hx : X.Algebraic) (hs : X.Simple) (x : G) :
    ∃ c : ℂ, ∀ f : Dual ℂ (Module.End ℂ X),
      mean x (fun g => f (X.ρ g)) = f (c • 1) := by
  have hf (f : Dual ℂ (Module.End ℂ X)) : Continuous (fun g => f (X.ρ g)) :=
    (hx.regular.linear f).continuous_scalar
  let D : Dual ℂ (Dual ℂ (Module.End ℂ X)) := {
    toFun f := mean x (fun g => f (X.ρ g))
    map_add' := fun f g => mean_add x (hf f) (hf g)
    map_smul' := fun c f => integral_smul c (fun k => f (X.ρ (atConj x k)))
  }
  obtain ⟨a,ha⟩ := (evalEquiv ℂ _).surjective D
  have he (f : Dual ℂ (Module.End ℂ X)) :
      f a = mean x (fun g => f (X.ρ g)) := DFunLike.congr_fun ha f
  have commute (k : coreK G) : a * X.ρ k.val = X.ρ k.val * a := by
    rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff ℂ]
    intro f
    rw [map_sub,sub_eq_zero]
    rw [show f (_ * _) = _ from he (f.comp (LinearMap.mulRight ℂ (X.ρ k.val))),
      show f (_ * _) = _ from he (f.comp (LinearMap.mulLeft ℂ (X.ρ k.val))),
      ← mean_shift x _ k]
    congr 1
    funext g
    change f (X.ρ (atConj g k) * X.ρ k.val) = f (X.ρ k.val * X.ρ g)
    rw [← map_mul, ← map_mul, atConj, inv_mul_cancel_right]
  have hc : (fun g => a * X.ρ g) = (fun g => X.ρ g * a) :=
    p.compactForm.zDense.ext (regular_const.mul_end hx.regular)
      (hx.regular.mul_end regular_const) (fun k hk => commute ⟨k,hk⟩)
  obtain ⟨c,rfl⟩ := hs.exists_smul_of_commutes a (congrFun hc)
  exact ⟨c,fun f => (he f).symm⟩

def MeanEq (x y : G) (X : FRep ℂ G) : Prop :=
  ∀ (v : X) (f : Dual ℂ X),
    mean x (fun g => f (X.ρ g v)) = mean y (fun g => f (X.ρ g v))

lemma mean_eq_simple (p : Placed G) {x y : G} (h : SameChar x y)
    {X : FRep ℂ G} (hx : X.Algebraic) (hs : X.Simple) : MeanEq x y X := by
  obtain ⟨a,ha⟩ := mean_scalar p hx hs x
  obtain ⟨b,hb⟩ := mean_scalar p hx hs y
  have htr : LinearMap.trace ℂ X (a • 1) = LinearMap.trace ℂ X (b • 1) := by
    rw [← ha, ← hb, mean,mean]
    change (∫ k, X.char (atConj x k) ∂Measure.haar) =
      ∫ k, X.char (atConj y k) ∂Measure.haar
    simp only [atConj,FRep.char_conj,h X hx]
  rw [map_smul,map_smul,LinearMap.trace_one,smul_eq_mul,smul_eq_mul] at htr
  have e : a = b := mul_right_cancel₀ (by exact_mod_cast hs.dim_pos.ne') htr
  subst b
  intro v f
  let q := f.comp (LinearMap.applyₗ v)
  exact (ha q).trans (hb q).symm

lemma mean_eq_module (p : Placed G) {x y : G} (h : SameChar x y)
    {Z : FRep ℂ G} (hz : Z.Algebraic) : MeanEq x y Z := by
  refine (p.algebraic hz).induction (P := fun W => W.Algebraic → MeanEq x y W)
    ?_ ?_ ?_ hz
  · intro X Y e ih hy v f
    have hx := e.algebraic_iff.mpr hy
    obtain ⟨e⟩ := e
    obtain ⟨v,rfl⟩ := e.surjective v
    have he : (fun g => f (Y.ρ g (e.toLinearEquiv v))) = fun g =>
        (f.comp e.toLinearEquiv.toLinearMap) (X.ρ g v) :=
      funext (fun g => (congrArg f (e.isIntertwining _ _ g v)).symm)
    rw [he]
    exact ih hx _ _
  · intro _ v f
    change mean x (fun _ => f v) = mean y (fun _ => f v)
    rfl
  · intro X Y hs _ ih hxy v f
    have hx := hxy.of_surjective (X.fst Y) (fun x => ⟨(x,0),rfl⟩)
    have hy := hxy.of_surjective (X.snd Y) (fun y => ⟨(0,y),rfl⟩)
    let a := f.comp (LinearMap.inl ℂ X Y)
    let b := f.comp (LinearMap.inr ℂ X Y)
    have he : (fun g => f ((X.prod Y).ρ g v)) =
        (fun g => a (X.ρ g v.1)) + (fun g => b (Y.ρ g v.2)) := by
      funext g
      change _ = f (X.ρ g v.1,0) + f (0,Y.ρ g v.2)
      rw [← map_add]
      exact congrArg f (Prod.ext (add_zero _).symm (zero_add _).symm)
    have ca := (hx v.1 a).continuous_scalar
    have cb := (hy v.2 b).continuous_scalar
    rw [he,mean_add _ ca cb,mean_add _ ca cb,
      mean_eq_simple p h hx hs v.1 a,ih hy v.2 b]

lemma mean_eq (p : Placed G) {x y : G} (h : SameChar x y)
    {f : G → ℂ} (hf : Regular ℂ f) : mean x f = mean y f := by
  obtain ⟨X,hx,v,a,ha⟩ := regular_is_coeff hf
  rw [funext ha]
  exact mean_eq_module p h (tensorGenerated_iff.mp hx) _ _

lemma no_lt (p : Placed G) {x y : G} (h : SameChar x y)
    {f : G → ℂ} (hf : Regular ℂ f)
    (hlt : ∀ a ∈ kOrbit x, ∀ b ∈ kOrbit y, (f a).re < (f b).re) : False := by
  let d := fun k => (f (atConj y k)).re - (f (atConj x k)).re
  have hpos k : 0 < d k := sub_pos.mpr (hlt _ ⟨k,rfl⟩ _ ⟨k,rfl⟩)
  have ix := intAt x hf.continuous_scalar
  have iy := intAt y hf.continuous_scalar
  have pos : 0 < ∫ k, d k ∂Measure.haar := by
    rw [integral_pos_iff_support_of_nonneg (fun k => (hpos k).le) (iy.re.sub ix.re)]
    rw [show Function.support d = univ from eq_univ_of_forall fun k => (hpos k).ne']
    exact isOpen_univ.measure_pos _ univ_nonempty
  have hpos' : 0 < RCLike.re (mean y f) - RCLike.re (mean x f) := by
    rw [mean,mean,← integral_re ix, ← integral_re iy, ← integral_sub iy.re ix.re]
    exact pos
  rw [mean_eq p h hf, sub_self] at hpos'
  exact lt_irrefl _ hpos'

end Mean

def realFns (s : Set G) : Subalgebra ℝ C(s, ℝ) where
  carrier := {f | ∃ g : G → ℂ, Regular ℂ g ∧ ∀ x : s, g x.val = f x}
  algebraMap_mem' c := ⟨_,regular_const (y := (c : ℂ)),fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_,ha.add hb, fun x => by simp [ea,eb]⟩
  mul_mem' := by
    rintro f g ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_,ha.mul hb, fun x => by simp [ea,eb]⟩

lemma realFns_separates {s : Set G} (h : Reflects s) :
    (realFns s).SeparatesPoints := by
  obtain ⟨r,hr,er⟩ := h
  intro x y hxy
  have : ∃ i j, x.val.val.val i j ≠ y.val.val.val i j := by
    by_contra! h
    exact hxy (Subtype.ext (Subtype.ext (Units.ext (Matrix.ext h))))
  obtain ⟨i,j,hij⟩ := this
  let b := y.val.val.val i j
  have hreg : Regular ℂ (fun z : G => z.val.val i j - b) :=
    (regular_subtype_val.units_val.matrix_elem i j).sub regular_const
  let f : C(s, ℝ) := ⟨fun z => Complex.normSq (z.val.val.val i j - b),
    Complex.continuous_normSq.comp (hreg.continuous_scalar.comp continuous_subtype_val)⟩
  have hf : f ∈ realFns s := by
    refine ⟨_, hreg.mul ((hr.matrix_elem j i).sub (regular_const (y := star b))), ?_⟩
    intro z
    change _ = (Complex.normSq (_ - b) : ℂ)
    rw [er z.val z.property, ← Complex.mul_conj, map_sub]
    rfl
  refine ⟨_,⟨f,hf,rfl⟩,?_⟩
  change Complex.normSq (x.val.val.val i j - b) ≠ Complex.normSq (b - b)
  simpa [sub_eq_zero] using hij

lemma conj_of_reflects (p : Placed G) {x y : G}
    (h : SameChar x y) (hr : Reflects (kOrbit x ∪ kOrbit y)) : IsConj x y := by
  by_contra hn
  have sep : ∀ a ∈ kOrbit x, a ∉ kOrbit y := by
    rintro a ⟨k,rfl⟩ ⟨l,e⟩
    exact hn ((isConj_iff.mpr ⟨k.val,rfl⟩).trans (isConj_iff.mpr ⟨l.val,e⟩).symm)
  let s := kOrbit x ∪ kOrbit y
  let : CompactSpace s :=
    isCompact_iff_compactSpace.mp ((p.compact_kOrbit x).union (p.compact_kOrbit y))
  let t : Set s := Subtype.val ⁻¹' kOrbit y
  have ht : IsClopen t := by
    have tc : tᶜ = Subtype.val ⁻¹' kOrbit x :=
      Set.ext fun a => ⟨(show _ from a.property).resolve_right, sep _⟩
    refine ⟨(p.compact_kOrbit y).isClosed.preimage continuous_subtype_val,
      isClosed_compl_iff.mp ?_⟩
    rw [tc]
    exact (p.compact_kOrbit x).isClosed.preimage continuous_subtype_val
  obtain ⟨⟨g,hg⟩,close⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (realFns s) (realFns_separates hr) (t.indicator (fun _ => 1))
      (ht.continuous_indicator continuous_const) (1/2) (by norm_num)
  obtain ⟨f,hf,ef⟩ := hg
  let : CompactSpace (coreK G) := isCompact_iff_compactSpace.mp p.compactForm.isCompact
  apply no_lt p h hf
  have hclose (u : s) :
      |(f u).re - t.indicator (fun _ => 1) u| < 1/2 := by
    rw [ef,Complex.ofReal_re,← Real.norm_eq_abs]
    exact close u
  intro a ha b hb
  have hx := hclose ⟨a,Or.inl ha⟩
  have hy := hclose ⟨b,Or.inr hb⟩
  rw [indicator_of_notMem (show _ ∉ t from sep _ ha),abs_lt] at hx
  rw [indicator_of_mem (show _ ∈ t from hb),abs_lt] at hy
  dsimp at hx hy
  linarith

public theorem sameChar_of_conj {x y : G} (e : IsConj x y) : SameChar x y := by
  obtain ⟨k,rfl⟩ := isConj_iff.mp e
  exact fun X _ => (X.char_conj k x).symm

/-- Characters separate semisimple conjugacy classes. -/
public theorem Placed.conj [CompactAPI] (p : Placed G) {x y : G}
    (hx : Module.End.IsSemisimple ((taut G).ρ x))
    (hy : Module.End.IsSemisimple ((taut G).ρ y))
    (h : SameChar x y) : IsConj x y := by
  obtain ⟨z,hz,r,hr,er⟩ := p.reflection (fun b : Bool => if b then y else x) (by
    rintro (_|_)
    · exact hx
    · exact hy)
  have e : IsConj x (z false) := hz false
  have e' : IsConj y (z true) := hz true
  refine e.trans ((conj_of_reflects p ?_ ⟨r,hr,?_⟩).trans e'.symm)
  · intro X hX
    rw [← sameChar_of_conj e X hX, ← sameChar_of_conj e' X hX]
    exact h X hX
  · rintro a (ha|ha)
    · exact er a (mem_iUnion.mpr ⟨false,ha⟩)
    · exact er a (mem_iUnion.mpr ⟨true,ha⟩)

end OAI.NumberTheory.Langlands.GM
