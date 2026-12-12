module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalCoupling
public import OAI.NumberTheory.Transcendence.Schanuel.Places.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Schanuel.Places.Extension
import all OAI.NumberTheory.Transcendence.Schanuel.Places.Dilation
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Scale

/-!
# Positive extension of the p-adic coupling

Tensorization reduces feasibility for a finite family of bridge requests
to the inequality for a single request. Positive extension and dilation
give the p-adic coupling for all positive temperatures.

The construction adapts `Schanuel.Places.Feasibility` and `Schanuel.Places.Dilation`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places Coupling

variable {p : ℕ} [Fact p.Prime] {X : Type}

@[expose] public section

/-- Norm charges for the places away from p. -/
def awayLogMean (μ : ProductFormula.Law p) [Fintype X] (x : X → ℂ) : ℝ :=
  μ.arch (fun σ => Real.log (eu (σ ∘ x))) +
    μ.unpaid (fun w => (ProductFormula.awayPlace w).lmax x)

/-- Only depends on the values on a finite set. -/
def DependsOnFiniteSet (f : ProductFormula.PadicAlgEquiv p → ℝ) : Prop :=
  ∃ t : Set ℂ, t.Finite ∧ ∀ σ τ : ProductFormula.PadicAlgEquiv p, (∀ x ∈ t, σ x = τ x) → f σ = f τ

structure LogBoundedCylinder (f : ProductFormula.PadicAlgEquiv p → ℝ) : Prop where
  light : ProductFormula.PadicLogBounded f
  view : DependsOnFiniteSet f

def SatisfiesBridgeBound [UltrametricAbsoluteValue ℂ] (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] {L L' : Layout Plane X} {r : ℝ},
    Move 1 L L' r →
    ∀ {x : X → ℂ}, x ≠ 0 →
    ∀ {f}, LogBoundedCylinder f → (∀ s : PadicSample u v 1, s.P.log L (s.π ∘ x) ≤ f s.σ) →
      due v L L' x r ≤ μ.paid f + awayLogMean μ x

end

lemma DependsOnFiniteSet.map₂ {f g : ProductFormula.PadicAlgEquiv p → ℝ}
    (hf : DependsOnFiniteSet f) (hg : DependsOnFiniteSet g) (op : ℝ → ℝ → ℝ) :
    DependsOnFiniteSet (fun σ => op (f σ) (g σ)) := by
  obtain ⟨t,ht,e⟩ := hf
  obtain ⟨u,hu,d⟩ := hg
  refine ⟨_, ht.union hu, fun σ τ h => ?_⟩
  dsimp only
  rw [e σ τ (fun _ hx => h _ (.inl hx)), d σ τ (fun _ hx => h _ (.inr hx))]

namespace LogBoundedCylinder

variable {f g : ProductFormula.PadicAlgEquiv p → ℝ}

lemma const (c : ℝ) : LogBoundedCylinder (fun _ : ProductFormula.PadicAlgEquiv p => c) :=
  ⟨ProductFormula.PadicLogBounded.const c, ∅, Set.finite_empty, fun _ _ _ => rfl⟩

lemma log (x : ℂ) : LogBoundedCylinder (fun σ : ProductFormula.PadicAlgEquiv p => (ProductFormula.padicPlace σ).log x) := by
  refine ⟨.log x, {x}, Set.finite_singleton _, fun σ τ h => ?_⟩
  exact congrArg (fun z => Real.log ‖z‖) (h x (Set.mem_singleton _))

lemma lmax [Finite X] [Nonempty X] (x : X → ℂ) :
    LogBoundedCylinder (fun σ : ProductFormula.PadicAlgEquiv p => (ProductFormula.padicPlace σ).lmax x) := by
  refine ⟨.lmax x, Set.range x, Set.finite_range _, fun σ τ h => ?_⟩
  exact congrArg Real.log (iSup_congr (fun i => congrArg norm (h _ ⟨i,rfl⟩)))

lemma add (hf : LogBoundedCylinder f) (hg : LogBoundedCylinder g) : LogBoundedCylinder (fun σ => f σ + g σ) :=
  ⟨hf.light.add hg.light, hf.view.map₂ hg.view (· + ·)⟩

lemma neg (hf : LogBoundedCylinder f) : LogBoundedCylinder (fun σ => -f σ) :=
  ⟨hf.light.neg, hf.view.map₂ hf.view (fun x _ => -x)⟩

lemma abs (hf : LogBoundedCylinder f) : LogBoundedCylinder (fun σ => |f σ|) :=
  ⟨hf.light.abs, hf.view.map₂ hf.view (fun x _ => |x|)⟩

lemma max (hf : LogBoundedCylinder f) (hg : LogBoundedCylinder g) : LogBoundedCylinder (fun σ => max (f σ) (g σ)) :=
  ⟨hf.light.max hg.light, hf.view.map₂ hg.view Max.max⟩

end LogBoundedCylinder

variable [UltrametricAbsoluteValue ℂ] {v : Profile} {u : LocalPriceExtension p} {μ : ProductFormula.Law p}

/-! ## Bridge requests -/

structure BridgeRequest where
  X : Type
  [fin : Fintype X]
  [nonempty : Nonempty X]
  L : Layout Plane X
  L' : Layout Plane X
  r : ℝ
  move : Move 1 L L' r
  x : X → ℂ
  nz : x ≠ 0

attribute [instance] BridgeRequest.fin BridgeRequest.nonempty

namespace BridgeRequest

def price (t : BridgeRequest) (s : PadicSample u v 1) : ℝ :=
  s.P.log t.L (s.π ∘ t.x)

def hurdle (μ : ProductFormula.Law p) (v : Profile) (t : BridgeRequest) : ℝ :=
  due v t.L t.L' t.x t.r - awayLogMean μ t.x

variable {I : Type} [Fintype I] [DecidableEq I] (t : I → BridgeRequest)

def pi : BridgeRequest where
  X := ∀ i, (t i).X
  L := Layout.pi (fun i => (t i).L)
  L' := Layout.pi (fun i => (t i).L')
  r := ∑ i, (t i).r
  move := Move.pi fun i => (t i).move
  x := tpi (fun i => (t i).x)
  nz := by
    choose j hj using fun i => Function.ne_iff.mp (t i).nz
    exact Function.ne_iff.mpr ⟨j, Finset.prod_ne_zero_iff.mpr fun i _ => hj i⟩

lemma price_pi (s : PadicSample u v 1) :
    (pi t).price s = ∑ i, (t i).price s := by
  dsimp [price, pi]
  rw [show s.π ∘ tpi (fun i => (t i).x) = tpi (fun i => s.π ∘ (t i).x) by ext; simp]
  exact s.P.log_prod _ (fun i => s.conjugated_ne (t i).nz)

omit [UltrametricAbsoluteValue ℂ]

lemma lmax_pi (w : Place) :
    w.lmax (pi t).x ≤ ∑ i, w.lmax (t i).x := by
  refine w.lmax_le (pi t).nz fun j => ?_
  change w.abv (∏ i, (t i).x (j i)) ≤ _
  rw [map_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => w.le_exp_lmax ..)

lemma arch_pi (σ : Arch) :
    Real.log (eu (σ ∘ (pi t).x)) = ∑ i, Real.log (eu (σ ∘ (t i).x)) := by
  change Real.log (eu (σ ∘ tpi (fun i => (t i).x))) = _
  rw [show σ ∘ tpi (fun i => (t i).x) = tpi (fun i => σ ∘ (t i).x) by ext; simp,
    eu_tpi, Real.log_prod (fun i _ => (eu_pos (conjugated_ne σ (t i).nz)).ne')]

lemma bill_pi (μ : ProductFormula.Law p) :
    awayLogMean μ (pi t).x ≤ ∑ i, awayLogMean μ (t i).x := by
  unfold awayLogMean
  rw [Finset.sum_add_distrib, ← mean_sum, ← mean_sum]
  exact add_le_add (congrArg _ (funext (arch_pi t))).le
    (μ.unpaid_mono (.lmax _) (.sum _ fun _ _ => .lmax _) (fun _ => lmax_pi t _))

lemma hurdle_pi (μ : ProductFormula.Law p) (v : Profile) :
    ∑ i, (t i).hurdle μ v ≤ (pi t).hurdle μ v := by
  unfold hurdle
  rw [Finset.sum_sub_distrib]
  refine sub_le_sub (le_of_eq ?_) (bill_pi t μ)
  have e (L : ∀ i, Layout Plane (t i).X) :
      ice v (Layout.pi L) (tpi (fun i => (t i).x)) = ∑ i, ice v (L i) (t i).x := by
    unfold ice
    rw [v.prod, Real.log_prod (fun i _ => (ice_pos_exp _ _ (t i).nz).ne')]
  simp only [pi, due, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end BridgeRequest

/-! ## Feasibility -/

def BridgeFeasible (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile) (f : PadicSample u v 1 → ℝ) : Prop :=
  ∃ (t : BridgeRequest) (g : ProductFormula.PadicAlgEquiv p → ℝ), LogBoundedCylinder g ∧ μ.paid g ≤ t.hurdle μ v ∧
    ∀ s : PadicSample u v 1, t.price s ≤ f s + g s.σ

namespace BridgeFeasible

lemma via {f : PadicSample u v 1 → ℝ} {g} (hg : LogBoundedCylinder g)
    (h : ∀ s, g s.σ - μ.paid g ≤ f s) : BridgeFeasible μ u v f := by
  refine ⟨BridgeRequest.pi (Empty.elim), _, hg.neg.add (.const (μ.paid g)), ?_, ?_⟩
  · rw [mean_add, mean_neg, μ.paid_const, neg_add_cancel]
    simpa using BridgeRequest.hurdle_pi Empty.elim μ v
  · intro s
    simp only [BridgeRequest.price_pi, Finset.univ_eq_empty, Finset.sum_empty]
    linarith only [h s]

lemma positive {f} (h : ∀ s, 0 ≤ f s) : BridgeFeasible μ u v f :=
  via (.const 0) (fun s => by simpa using h s)

lemma bound (x : ℂ) :
    ∃ c, BridgeFeasible μ u v (fun s => c - |(ProductFormula.padicPlace s.σ).log x|) :=
  ⟨μ.paid (fun σ => |(ProductFormula.padicPlace σ).log x|),
    via (LogBoundedCylinder.log x).abs.neg (fun s => by rw [mean_neg]; simp)⟩

lemma add {f g} (hf : BridgeFeasible μ u v f) (hg : BridgeFeasible μ u v g) : BridgeFeasible μ u v (fun s => f s + g s) := by
  obtain ⟨t,a,ha,la,pa⟩ := hf
  obtain ⟨u',b,hb,lb,pb⟩ := hg
  refine ⟨BridgeRequest.pi (cond · t u'), _, ha.add hb, ?_, fun s => ?_⟩
  · rw [mean_add]
    refine le_trans ?_ (BridgeRequest.hurdle_pi _ μ v)
    rw [Fintype.sum_bool]
    exact add_le_add la lb
  · rw [BridgeRequest.price_pi, Fintype.sum_bool, add_add_add_comm (f s)]
    exact add_le_add (pa s) (pb s)

lemma consistent (hc : SatisfiesBridgeBound μ u v) : ¬ BridgeFeasible μ u v (fun _ => -1) := by
  rintro ⟨t,g,hg,le,h⟩
  have k := hc t.move t.nz ((LogBoundedCylinder.const (-1)).add hg) h
  rw [mean_add, μ.paid_const] at k
  unfold BridgeRequest.hurdle at le
  linarith only [k, le]

lemma ticket (t : BridgeRequest) :
    BridgeFeasible μ u v (fun s => t.price s - t.hurdle μ v) :=
  ⟨t, _, .const (t.hurdle μ v), (μ.paid_const _).le, fun _ => (sub_add_cancel ..).ge⟩

end BridgeFeasible

/-- Adapt Haar's extension to the case of all our places finite,
using 1 for the order unit. Trick: add a dummy point of unit mass
over an archimedean place. -/
lemma realize (hc : SatisfiesBridgeBound μ u v) :
    ∃ M : (PadicSample u v 1 → ℝ) →ₗ[ℝ] ℝ, M (fun _ => 1) = 1 ∧
      ∀ {f}, PadicSampleLogBounded f → BridgeFeasible μ u v f → 0 ≤ M f := by
  let π : Option (PadicSample u v 1) → Place :=
    fun o => o.elim (.arch 1) (fun s => ProductFormula.padicPlace s.σ)
  obtain ⟨M,hM,pos⟩ := extension π (fun f => BridgeFeasible μ u v (fun s => f (some s) + f none))
    (fun h => BridgeFeasible.positive (fun _ => add_nonneg (h _) (h _)))
    (fun {f g} hf hg => by
      simp_rw [add_add_add_comm (f (some _)) (g (some _))]
      exact hf.add hg)
    (fun x => by
      obtain ⟨c,h⟩ := BridgeFeasible.bound (μ := μ) (u := u) (v := v) x
      refine ⟨c + |(π none).log x|, ?_⟩
      convert h using 1
      funext
      dsimp only
      rw [show (π (some _)).a = 0 from rfl, show (π none).a = 1 from rfl,
        mul_zero, zero_sub, mul_one, add_sub_cancel_right, add_comm]
      rfl)
    (fun h => BridgeFeasible.consistent hc (by simpa [π, ProductFormula.padicPlace] using h))
  let lift : (PadicSample u v 1 → ℝ) →ₗ[ℝ] Option (PadicSample u v 1) → ℝ :=
    { toFun := fun f o => o.elim 0 f
      map_add' := fun _ _ => funext fun o => by cases o; exact (add_zero _).symm; rfl
      map_smul' := fun c _ => funext fun o => by cases o; exact (smul_zero c).symm; rfl }
  have light {f} (hf : PadicSampleLogBounded f) : LogBoundedOn π (lift f) := by
    obtain ⟨g,hg,nn,h⟩ := hf.exists_global
    refine (hg.comp π).mono_abs ?_
    rintro (_ | s)
    · simpa [lift] using nn (π none)
    · exact h s
  refine ⟨M.comp lift, ?_, fun hf h => pos (light hf) ?_⟩
  · change M (lift (fun _ => 1)) = _
    have hl := light (PadicSampleLogBounded.const 1)
    refine Eq.trans (le_antisymm ?_ ?_) hM <;> rw [← sub_nonneg, ← mean_sub]
    · exact pos (.sub .a hl) (BridgeFeasible.positive (by simp [lift,π,ProductFormula.padicPlace]))
    · exact pos (hl.sub .a) (BridgeFeasible.positive (by simp [lift,π,ProductFormula.padicPlace]))
  · simpa [lift] using h

/-! ## All temperatures -/

def dilateSample (hv : TightConic v) {g : ℝ} (hg : 0 < g) (s : PadicSample u v 1) : PadicSample u v g :=
  ⟨s.σ, _, s.friendly.dilate hg (mul_one _).symm (cold_resize hv hg)⟩

theorem exists_jointMean (hv : TightConic v) (ℬ : PadicJointMean μ u v 1) :
    ∀ g : ℝ, 0 < g → Nonempty (PadicJointMean μ u v g) := by
  intro g hg
  refine ⟨{
    paid := ℬ.paid.comp (LinearMap.funLeft ℝ ℝ (dilateSample hv hg))
    nonneg := fun {f} hf h => ℬ.nonneg (hf.comp (dilateSample hv hg)) (fun _ => h _)
    project := ℬ.project
    bridge := ?_ }⟩
  intro X _ _ L L' r h x hx
  have h' : Move 1 (L.map (g⁻¹ • ·)) (L'.map (g⁻¹ • ·)) (g⁻¹*r) := by
    simpa using move_map h (inv_pos.mpr hg) (inv_mul_cancel₀ hg.ne').symm 0
  change due v L L' x r ≤ ℬ.paid (fun s => (dilateSample hv hg s).P.log L (s.π ∘ x)) + _
  rw [← due_resize hv hg hx]
  refine (mul_le_mul_of_nonneg_left (ℬ.bridge h' x hx) hg.le).trans_eq ?_
  simp only [one_mul, mul_add, dilateSample, NonarchimedeanPrice.dilate_log, mean_const_mul]

public theorem adjustable_of_bridge_bound (hv : TightConic v)
    (first : ProductFormula.Adjustable (fun μ : ProductFormula.Law p => Places.Source v μ.toLaw))
    (hc : ∀ μ, SatisfiesBridgeBound μ u v) : ProductFormula.Adjustable (HasLocalCouplings u v) := by
  intro μ₀
  obtain ⟨μ,first,height,mass⟩ := first μ₀
  obtain ⟨M,h1,pos⟩ := realize (hc μ)
  have const (c : ℝ) : M (fun _ => c) = c := by
    simpa [h1] using mean_const_mul M c (fun _ => 1)
  have nn {f} (hf : PadicSampleLogBounded f) (h : ∀ s, 0 ≤ f s) : 0 ≤ M f :=
    pos hf (BridgeFeasible.positive h)
  let push := M.comp (LinearMap.funLeft ℝ ℝ PadicSample.σ)
  have proj {f} (hf : LogBoundedCylinder f) : push f = μ.paid f := by
    have ge {g} (hg : LogBoundedCylinder g) : μ.paid g ≤ push g := by
      change _ ≤ M (fun s => g s.σ)
      rw [← const (μ.paid g), ← sub_nonneg, ← mean_sub]
      exact pos ((hg.light.comp _).sub (PadicSampleLogBounded.const _)) (BridgeFeasible.via hg (fun _ => le_rfl))
    refine (ge hf).antisymm' ?_
    simpa only [mean_neg, neg_le_neg_iff] using ge hf.neg
  let ν : ProductFormula.Law p := { μ with
    paid := push
    paid_nonneg := fun {_} hf h => nn (hf.comp _) (fun _ => h _)
    prod := fun x => by rw [proj (.log _)]; exact μ.prod x }
  refine ⟨ν, ⟨?_, ?_⟩, Eq.trans ?_ height, ?_⟩
  · intro t ht
    obtain ⟨B⟩ := first t ht
    refine ⟨{ B with bridge := ?_ }⟩
    intro X _ _ L L' r h x hx
    refine (B.bridge h x hx).trans_eq ?_
    exact congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl
      (congrArg₂ (· + ·) (proj (.lmax x)).symm rfl))
  · refine exists_jointMean hv {
      paid := M
      nonneg := nn
      project := fun _ => rfl
      bridge := ?_ }
    intro X _ _ L L' r h x hx
    let t : BridgeRequest := ⟨X, L, L', r, h, x, hx⟩
    rw [one_mul, ← sub_le_iff_le_add]
    change t.hurdle μ v ≤ _
    rw [← const (t.hurdle μ v), ← sub_nonneg, ← mean_sub]
    exact pos ((PadicSampleLogBounded.price ..).sub (PadicSampleLogBounded.const _)) (BridgeFeasible.ticket t)
  · ext x
    exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (proj ((LogBoundedCylinder.log x).max (.const 0))) rfl)
  · intro s t ht he
    refine Eq.trans ?_ (mass s t ht he)
    refine proj ⟨(ProductFormula.PadicLogBounded.const 1).indicator s, t, ht, fun σ τ h => ?_⟩
    have e : σ ∈ s ↔ τ ∈ s := ⟨he σ τ h, he τ σ (fun x hx => (h x hx).symm)⟩
    by_cases hs : σ ∈ s
    · simp [hs, e.mp hs]
    · simp [hs, e.not.mp hs]

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
