module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Small neighborhoods of a positive flag

Throughout, we can take these to be translates by a sufficiently small matrix
around the identity. We record:

* the big cell section as such a matrix;
* a local holomorphic lift to matrices;
* small translates remain positive and even given by a small isometry, via IFT;
* comparison to VHS flag neighborhoods, to reuse the disc principle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open H VHS Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n] {g : Mat n}

lemma mat_inv_analytic (hg : IsUnit g) : AnalyticAt ℂ (fun a : Mat n => a⁻¹) g := by
  simp only [nonsing_inv_eq_ringInverse]
  exact analyticAt_inverse hg.unit

variable {F G : Filtration n}

open Module (finrank)

lemma finrank_push (hg : IsUnit g) (F : Filtration n) (p : ℤ) :
    finrank ℂ (push g F p) = finrank ℂ (F p) :=
  (Submodule.equivMapOfInjective g.mulVecLin
    (mulVec_injective_of_isUnit hg) (F p)).finrank_eq.symm

lemma push_eq_of_maps (hg : IsUnit g)
    (hr : ∀ p, finrank ℂ (G p) ≤ finrank ℂ (F p))
    (hm : ∀ p, ∀ x ∈ F p, g *ᵥ x ∈ G p) :
    push g F = G :=
  funext fun p => Submodule.eq_of_le_of_finrank_le
    (Submodule.map_le_iff_le_comap.mpr fun _ hx => hm p _ hx)
    ((finrank_push hg F p).symm ▸ hr p)

namespace Pairing
namespace Positive

variable {B : Pairing n} (hf : B.Positive F)
include hf

lemma gr_vanish {p q : ℤ} (h : q < p) {x : n → ℂ} (hx : x ∈ F p) :
    B.gr F q *ᵥ x = 0 := by
  rw [gr, sub_mulVec, (hf.proj q).fix _ (hf.anti h.le hx),
    (hf.proj (q+1)).fix _ (hf.anti h hx), sub_self]

lemma push_eq_sum (ha : Antitone G) (hr : ∀ p, finrank ℂ (G p) ≤ finrank ℂ (F p))
    (T : ℤ → Mat n) (ht : ∀ p ∈ B.steps, ∀ x, T p *ᵥ x ∈ G p)
    (hg : g = ∑ p ∈ B.steps, T p * B.gr F p)
    (hu : IsUnit g) : Spec.push g F = G := by
  refine push_eq_of_maps hu hr fun p x hx => ?_
  rw [hg, sum_mulVec]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← mulVec_mulVec]
  rcases lt_or_ge q p with h|h
  · rw [hf.gr_vanish h hx, mulVec_zero]
    exact zero_mem _
  · exact ha h (ht q hq _)

lemma sum_P_gr : ∑ p ∈ B.steps, B.P F p * B.gr F p = 1 := by
  simp [hf.P_mul_gr, hf.sum_gr]

/-- The big cell lift, graph projection in each column. -/
def graph (_hf : B.Positive F) (G : Filtration n) (p : ℤ) : Mat n :=
  Classical.epsilon fun T => ∀ x, T *ᵥ x ∈ G p ∧
    B.P F p *ᵥ T *ᵥ x = B.P F p *ᵥ x

def lift (G : Filtration n) := ∑ p ∈ B.steps, hf.graph G p * B.gr F p

private def gate (_hf : B.Positive F) (p : ℤ) (g : Mat n) := 1 + (g - 1) * B.P F p

private lemma graph_spec (p : ℤ) (hg : IsUnit (hf.gate p g)) :
    hf.graph (Spec.push g F) p = g * B.P F p * (hf.gate p g)⁻¹ := by
  let S := Spec.push g F p
  let P := B.P F p
  have eqn (z : n → ℂ) :
      hf.gate p g *ᵥ z = z + (g *ᵥ P *ᵥ z - P *ᵥ z) := by
    rw [gate, add_mulVec, one_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  have proj : Projects P (F p) := hf.proj p
  have sol (x : n → ℂ) :
      hf.graph (Spec.push g F) p *ᵥ x ∈ S ∧ P *ᵥ hf.graph (Spec.push g F) p *ᵥ x = P *ᵥ x := by
    apply Classical.epsilon_spec (p := fun T : Mat n =>
      ∀ x, T *ᵥ x ∈ S ∧ P *ᵥ T *ᵥ x = P *ᵥ x) _ x
    refine ⟨g * P * (hf.gate p g)⁻¹, fun y => ?_⟩
    obtain ⟨z,rfl⟩ := mat_surj hg y
    rw [mulVec_mulVec, mul_assoc _ _ (hf.gate p g), mat_inv_mul hg, mul_one,
      ← mulVec_mulVec, eqn]
    refine ⟨⟨_,proj.mem _,rfl⟩, ?_⟩
    rw [mulVec_add, mulVec_sub, proj.fix _ (proj.mem z)]
    abel
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨⟨y,hy,ey⟩,h⟩ := sol x
  change g *ᵥ y = _ at ey
  rw [← ey] at h ⊢
  let z := y + (x - g *ᵥ y)
  have hz : P *ᵥ z = y := by
    unfold z
    rw [mulVec_add, mulVec_sub, proj.fix _ hy, h, sub_self, add_zero]
  have gz : hf.gate p g *ᵥ z = x := by rw [eqn, hz]; unfold z; abel
  rw [← gz, mulVec_mulVec, mul_assoc _ _ (hf.gate p g),
    mat_inv_mul hg, mul_one, ← mulVec_mulVec, hz]

lemma lift_self : hf.lift F = 1 := by
  have h (p : ℤ) := hf.graph_spec (g := 1) p (by simp [gate])
  simp only [push_one, gate, sub_self, zero_mul, add_zero, inv_one, mul_one, one_mul] at h
  simp [lift, h, hf.sum_P_gr]

private lemma gate_ok :
    ∀ᶠ g in 𝓝 1, ∀ p ∈ B.steps, IsUnit (hf.gate p g) := by
  rw [eventually_all_finset]
  intro p _
  have c : ContinuousAt (hf.gate p) 1 := by unfold gate; fun_prop
  exact c.eventually (Units.isOpen.mem_nhds (by simp [gate]))

lemma analytic_lift :
    AnalyticAt ℂ (fun g => hf.lift (Spec.push g F)) 1 := by
  unfold lift
  apply Finset.analyticAt_fun_sum
  intro p hp
  apply AnalyticAt.mul _ analyticAt_const
  have h : AnalyticAt ℂ (hf.gate p) 1 := by unfold gate; fun_prop
  have hi : AnalyticAt ℂ (fun g => (hf.gate p g)⁻¹) 1 :=
    (mat_inv_analytic (by simp [gate])).comp h
  have ha : AnalyticAt ℂ (fun g => g * B.P F p * (hf.gate p g)⁻¹) 1 := by fun_prop
  exact ha.congr (hf.gate_ok.mono fun _ hg => (hf.graph_spec p (hg p hp)).symm)

lemma tendsto_lift :
    Tendsto (fun g => hf.lift (Spec.push g F)) (𝓝 1) (𝓝 1) := by
  simpa [ContinuousAt, hf.lift_self] using! hf.analytic_lift.continuousAt

lemma lift_spec :
    ∀ᶠ g in 𝓝 1, Spec.push (hf.lift (Spec.push g F)) F = Spec.push g F := by
  have hu : ∀ᶠ g : Mat n in 𝓝 1, IsUnit g := Units.isOpen.mem_nhds isUnit_one
  filter_upwards [hf.gate_ok, hf.tendsto_lift.eventually hu, hu] with g hgate hl hg
  apply hf.push_eq_sum (T := hf.graph _) _ _ _ rfl hl
  · exact fun _ _ hp => Submodule.map_mono (hf.anti hp)
  · exact fun p => (finrank_push hg F p).le
  · intro p hp x
    rw [hf.graph_spec p (hgate p hp), ← mulVec_mulVec, ← mulVec_mulVec]
    exact mulVec_mem_push _ ((hf.proj p).mem _)

end Positive

end Pairing

variable {B : Pairing n}

namespace Pairing

private def fromOp : Op (n → ℂ) →L[ℂ] Mat n :=
  (LinearMap.toMatrix'.toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

private lemma op_apply (t : Op (n → ℂ)) (x : n → ℂ) : fromOp t *ᵥ x = t x :=
  LinearMap.toMatrix'_mulVec _ _

private lemma op_flag (a : Flag B.model) (p : ℤ) :
    fromOp (a.P p) = B.P a.fil p := by
  rw [P, dite_eq_left a.pos]
  rfl

private lemma ranks (hf : B.Positive F) (hp : B.Positive G)
    (hr : ∀ p ∈ B.steps, finrank ℂ (G p) ≤ finrank ℂ (F p)) (p : ℤ) :
    finrank ℂ (G p) ≤ finrank ℂ (F p) := by
  by_cases h : p ∈ B.steps
  · exact hr p h
  · rw [show G p = F p from hp.flag.outside hf.flag h]

end Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → Filtration n} {x : E}

/-- Local analytic trivialization through the identity. -/
def FramedAt (f : E → Filtration n) (x : E) : Prop :=
  ∃ u : E → Mat n, AnalyticAt ℂ u x ∧ u x = 1 ∧
    ∀ᶠ y in 𝓝 x, f y = push (u y) (f x)

lemma FramedAt.of_horizontal (hf : Horizontal f x)
    (hp : ∀ᶠ y in 𝓝 x, B.Positive (f y)) : FramedAt f x := by
  have h := hp.self_of_nhds
  choose S hS ha hm using fun p => hf.lift_op (h.flag.P p) (h.flag.P_mem p)
  let T y p := Pairing.fromOp (S p y)
  let u y := ∑ p ∈ B.steps, T y p * B.gr (f x) p
  have atT (p) : AnalyticAt ℂ (T · p) x := by
    unfold T
    exact ((Pairing.fromOp (n := n)).analyticAt _).comp (ha p)
  have au : AnalyticAt ℂ u x := by
    unfold u
    refine Finset.analyticAt_fun_sum _ fun p _ => ?_
    exact (atT p).mul analyticAt_const
  have ex (p) : T x p = B.P (f x) p := by
    unfold T; rw [hS, Pairing.op_flag]; rfl
  have eu : u x = 1 := by simp [u, ex, h.sum_P_gr]
  refine ⟨u, au, eu, ?_⟩
  filter_upwards [hp,
    B.steps.eventually_all.mpr (fun p _ => hm p),
    B.steps.eventually_all.mpr (fun p _ => hf.rank p),
    au.continuousAt.eventually (Units.isOpen.mem_nhds (show IsUnit (u x) by simp only [eu, isUnit_one]))]
    with y hy hmem hr hu
  exact (h.push_eq_sum hy.anti (Pairing.ranks h hy hr)
    (T y) (fun p pp v => by unfold T; rw [Pairing.op_apply]; exact hmem p pp v) rfl hu).symm

lemma FramedAt.push (hf : FramedAt f x) {g : E → Mat n} (ha : AnalyticAt ℂ g x)
    (hu : IsUnit (g x)) : FramedAt (fun z => push (g z) (f z)) x := by
  obtain ⟨u,au,eu,e⟩ := hf
  refine ⟨fun z => g z * u z * (g x)⁻¹, (ha.mul au).mul analyticAt_const,
    by simp only [eu, mul_one, mat_mul_inv hu], e.mono fun z hz => ?_⟩
  beta_reduce
  rw [hz, ← push_mul, ← push_mul, mul_assoc _ (g x)⁻¹, mat_inv_mul hu, mul_one]

lemma FramedAt.comp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {φ : D → E} {w : D} (hf : FramedAt f (φ w))
    (ha : AnalyticAt ℂ φ w) : FramedAt (f ∘ φ) w :=
  let ⟨u,au,eu,e⟩ := hf
  ⟨u ∘ φ, au.comp ha, eu, ha.continuousAt.eventually e⟩

/-- Good chart neighborhood: close lift, acts correctly, analytically varies on flag. -/
structure Pairing.Positive.ChartAt (hf : B.Positive F) (G : Filtration n)
    (U : Set (Mat n)) : Prop where
  mem : hf.lift G ∈ U
  push : Spec.push (hf.lift G) F = G
  analytic : AnalyticAt ℂ (fun g => hf.lift (Spec.push g G)) 1

lemma Pairing.Positive.chartAt (hf : B.Positive F)
    {U : Set (Mat n)} (hu : U ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 1, hf.ChartAt (Spec.push g F) U := by
  filter_upwards [hf.tendsto_lift.eventually hu, hf.lift_spec, hf.analytic_lift.eventually_analyticAt]
    with g hm hp ha
  refine ⟨hm,hp,?_⟩
  simp_rw [← push_mul]
  rw [← one_mul g] at ha
  have m : AnalyticAt ℂ (fun h => h * g) 1 := analyticAt_id.mul analyticAt_const
  exact AnalyticAt.comp (f := fun h => h * g) ha m

lemma FramedAt.lift {U : Set (Mat n)} {h : B.Positive F} (hf : FramedAt f x)
    (hc : h.ChartAt (f x) U) :
    AnalyticAt ℂ (fun z => h.lift (f z)) x := by
  obtain ⟨u,au,eu,e⟩ := hf
  have ha := hc.analytic
  rw [← eu] at ha
  exact (ha.comp au).congr (e.mono fun _ he => congrArg h.lift he.symm)

namespace Pairing

lemma Positive.flag_near (hf : B.Positive F) {U : Set (Mat n)}
    (hu : U ∈ 𝓝 1) :
    ∀ᶠ a in 𝓝 hf.flag, ∃ g ∈ U, Spec.push g F = a.fil := by
  let T (a : Flag B.model) (p : ℤ) := fromOp (a.P p)
  let u a := ∑ p ∈ B.steps, T a p * B.gr F p
  have c (p : ℤ) : Continuous (T · p) :=
    fromOp.continuous.comp (Flag.continuous_P _)
  have cu : Continuous u := continuous_finsetSum _ fun p _ => (c p).mul continuous_const
  have eg : u hf.flag = 1 := by
    have e (p) : T hf.flag p = B.P F p := op_flag _ _
    simp [u, e, hf.sum_P_gr]
  have tu : Tendsto u (𝓝 hf.flag) (𝓝 1) := by rw [← eg]; exact cu.continuousAt
  filter_upwards [tu.eventually hu, tu.eventually (Units.isOpen.mem_nhds isUnit_one),
    hf.flag.eventually_close] with a ha hi he
  refine ⟨_,ha,hf.push_eq_sum a.pos.anti (fun p => ?_) (T a)
    (fun p _ v => by unfold T; rw [op_apply]; exact a.P_mem _ _) rfl hi⟩
  let π : a.fil p →ₗ[ℂ] F p :=
    (hf.flag.P p).toLinearMap.restrict (fun _ _ => hf.flag.P_mem _ _)
  exact LinearMap.finrank_le_finrank_of_injective (f := π) fun x y h =>
    Subtype.ext (Flag.injOn_P (he p) x.2 y.2 (congrArg Subtype.val h))

variable (B F)

/-- Skew projection of lower blocks. -/
private def tilt : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap
  { toFun := fun x => ∑ p ∈ B.steps,
      ((1 - B.P F p) * x * B.gr F p -
        B.gr F p * (B.Q⁻¹ * xᴴ * B.Q) * (1 - B.P F p))
    map_add' := by
      simp only [mul_add, add_mul, conjTranspose_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      intros
      abel
    map_smul' := by
      simp [Finset.smul_sum, smul_sub] }

private lemma tilt_apply (x : Mat n) : tilt F B x = ∑ p ∈ B.steps,
    ((1 - B.P F p) * x * B.gr F p -
      B.gr F p * (B.Q⁻¹ * xᴴ * B.Q) * (1 - B.P F p)) := rfl

variable {B F}

namespace Positive

variable (hf : B.Positive F)
include hf

private lemma skew_tilt (x : Mat n) : B.Skew (tilt F B x) := by
  rw [tilt_apply, Skew, conjTranspose_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have aux {x y : Mat n} (e : xᴴ * B.Q = B.Q * y) :
      (x-y)ᴴ * B.Q + B.Q * (x-y) = 0 := by
    have e' := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul, conjTranspose_mul, B.herm.eq, conjTranspose_conjTranspose] at e'
    rw [conjTranspose_sub, sub_mul, mul_sub, e, e']
    abel
  refine Finset.sum_eq_zero fun p _ => aux ?_
  have ee : (1 - B.P F p)ᴴ * B.Q = B.Q * (1 - B.P F p) := by
    simp [sub_mul, mul_sub, hf.P_self]
  rw [conjTranspose_mul, conjTranspose_mul, mul_assoc, mul_assoc, ee,
    ← mul_assoc B.Q, ← mul_assoc B.Q, ← hf.gr_self]
  simp only [← mul_assoc]
  rw [mul_assoc _ B.Q B.Q⁻¹, mat_mul_inv B.isUnit, mul_one]

private lemma resid_tilt (x : Mat n) (p : ℤ) (v : n → ℂ) (hv : v ∈ F p) :
    (x - tilt F B x) *ᵥ v ∈ F p := by
  nth_rw 1 [← mul_one x]
  rw [← hf.sum_gr, Finset.mul_sum, tilt_apply, ← Finset.sum_sub_distrib, sum_mulVec]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [sub_sub_eq_add_sub, add_comm, add_sub_assoc, sub_mul, sub_mul, one_mul,
    sub_sub_cancel, add_mulVec]
  rcases le_or_gt p q with h|h
  · apply hf.anti h
    simp only [← mulVec_mulVec]
    exact add_mem ((hf.proj_gr _).mem _).1 ((hf.proj _).mem _)
  · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (hf.proj _).fix _ (hf.anti h.le hv),
      sub_self, mulVec_zero, zero_add, ← mulVec_mulVec, hf.gr_vanish h hv, mulVec_zero]
    exact zero_mem _

/-- Factor near identity by IFT to move the flag by a small isometry. -/
lemma near_isom {U : Set (Mat n)} (hu : U ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 1, ∃ m ∈ U, B.Isom m ∧ Spec.push m F = Spec.push g F := by
  let t := tilt F B
  let e := fun x => NormedSpace.exp (t x)
  let p := fun x => 1 + (x - t x)
  have e0 : e 0 = 1 := by simp [e]
  have p0 : p 0 = 1 := by simp [p]
  have de : HasStrictFDerivAt e t 0 := by
    have d : HasStrictFDerivAt NormedSpace.exp (1 : Mat n →L[ℝ] Mat n) (t 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact d.comp _ t.hasStrictFDerivAt
  have dp : HasStrictFDerivAt p (1 - t) 0 :=
    (1 - t).hasStrictFDerivAt.const_add 1
  have d := de.mul' dp
  erw [e0, p0, MulOpposite.op_one, one_smul, one_smul] at d
  have nb := d.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr fun x => ⟨x, sub_add_cancel x (t x)⟩)
  rw [Pi.mul_apply, e0, p0, one_mul] at nb
  have nc : Filter.map (e * p) (𝓝 0) = 𝓝 1 := nb
  rw [← nc, eventually_map]
  have te : Tendsto e (𝓝 0) (𝓝 1) := by rw [← e0]; exact de.continuousAt
  have tp : Tendsto p (𝓝 0) (𝓝 1) := by rw [← p0]; exact dp.continuousAt
  filter_upwards [te.eventually hu, tp.eventually (Units.isOpen.mem_nhds isUnit_one)]
    with x hx hp
  refine ⟨_,hx,(hf.skew_tilt x).exp,?_⟩
  have h : Spec.push (p x) F = F := by
    refine push_eq_of_maps hp (fun _ => le_rfl) fun i v hv => ?_
    unfold p
    rw [add_mulVec, one_mulVec]
    exact add_mem hv (hf.resid_tilt x i v hv)
  rw [Pi.mul_apply, push_mul, h]

lemma near : ∀ᶠ g in 𝓝 1, B.Positive (Spec.push g F) := by
  filter_upwards [hf.near_isom Filter.univ_mem] with g hg
  obtain ⟨m,_,hm,he⟩ := hg
  exact he ▸ hf.push hm

end Positive

end Pairing

lemma Pairing.isom_period {s : Set E} (hs : IsOpen s) (hc : IsPreconnected s)
    (hp : ∀ x ∈ s, B.Positive (f x))
    (hf : ∀ x ∈ s, Horizontal f x) {y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ g, B.Isom g ∧ push g (f x) = f y := by
  refine hc.induction₂ (fun x y => ∃ g, B.Isom g ∧ push g (f x) = f y) ?_ ?_ ?_ hx hy
  · intro x hx
    obtain ⟨u, au, ux, eu⟩ := FramedAt.of_horizontal (hf x hx)
      ((Filter.eventually_mem_set.mpr (hs.mem_nhds hx)).mono hp)
    have tu : Tendsto u (𝓝 x) (𝓝 1) := by rw [← ux]; exact au.continuousAt
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [eu, tu.eventually ((hp x hx).near_isom Filter.univ_mem)] with y ey h
    obtain ⟨m,_,hm,he⟩ := h
    exact ⟨m,hm,he.trans ey.symm⟩
  · rintro x y z _ _ _ ⟨g,hg,eg⟩ ⟨m,hm,em⟩
    exact ⟨m*g, hm.mul hg, by rw [push_mul, eg, em]⟩
  · rintro x y _ _ ⟨g,hg,eg⟩
    exact ⟨_,hg.inv, by rw [← eg, ← push_mul, mat_inv_mul hg.isUnit, push_one]⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
