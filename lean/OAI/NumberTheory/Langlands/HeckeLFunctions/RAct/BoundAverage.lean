module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct
import OAI.MeasureTheory.Langlands.HaarProb
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Averaging on bounded vectors
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.RAct

open MeasureTheory.Langlands

open Set
variable {G H : Type} [Group G] [Group H]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Closing

open _root_.MeasureTheory Filter Topology

variable (a : RAct G E)

def pair (g : G) : (E → E) × (E → E) := (a g, a g⁻¹)

/-- The strong closure (paired with inverse). -/
def Shell {c : NNReal} (_ : ∀ g, ‖a g‖ ≤ c) : Type :=
  closure (range (pair a))

variable {a} {c : NNReal} (h : ∀ g, ‖a g‖ ≤ c)
local notation "D" => Shell a h

instance : TopologicalSpace D :=
  inferInstanceAs (TopologicalSpace (closure (range (pair a))))

instance : T2Space D := inferInstanceAs (T2Space (closure (range (pair a))))

def seed (g : G) : D := ⟨pair a g,subset_closure (mem_range_self _)⟩
lemma dense : DenseRange (seed h) := by
  exact ((denseRange_inclusion_iff (s := range (pair a)) subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

def val (p : D) : (E → E) × (E → E) := p.val

lemma cont_val : Continuous (val h) := continuous_subtype_val

instance : Inv D where
  inv p := ⟨(val h p).swap, by
    refine (dense h).induction_on p
      (isClosed_closure.preimage (continuous_swap.comp (cont_val h))) fun g => subset_closure ⟨g⁻¹,?_⟩
    simp [seed,val,pair]⟩

lemma cinv : Continuous (fun p : D => p⁻¹) :=
  (continuous_swap.comp (cont_val h)).subtype_mk _

def ev (p : D) : E → E := (val h p).1

lemma cont_ev (x) : Continuous (fun p => ev h p x) :=
  (continuous_apply x).comp (cont_val h).fst

lemma joint : Continuous (fun px : D × E => ev h px.1 px.2) := by
  refine continuous_prod_of_continuous_lipschitzWith' _ c ?_ ?_
  · intro p
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dense h).induction_on p
      (isClosed_le ((cont_ev h x).dist (cont_ev h y)) continuous_const) fun g => ?_
    exact ((a g).lipschitzWith.weaken (h g)).dist_le_mul _ _
  · exact cont_ev h

def op (p q : D) := (ev h q ∘ ev h p, ev h p⁻¹ ∘ ev h q⁻¹)

lemma cont_op : Continuous (fun z : D × D => op h z.1 z.2) :=
  (continuous_pi fun x =>
    (joint h).comp (continuous_snd.prodMk ((cont_ev h x).comp continuous_fst))).prodMk
      (continuous_pi fun x =>
        (joint h).comp (((cinv h).comp continuous_fst).prodMk
          ((cont_ev h x).comp ((cinv h).comp continuous_snd))))

lemma seed_op (g k) : val h (seed h (g*k)) = op h (seed h g) (seed h k) := by
  change (⇑(a (g*k)), ⇑(a ((g*k)⁻¹))) = _
  rw [mul_inv_rev]
  exact Prod.ext (funext (a.step g k)) (funext (a.step k⁻¹ g⁻¹))

instance : Mul D where
  mul p q := ⟨op h p q, by
    exact (dense h).induction_on₂ (isClosed_closure.preimage (cont_op h))
      (fun g k => subset_closure ⟨g*k,seed_op h g k⟩) p q⟩

instance : ContinuousMul D where
  continuous_mul := (cont_op h).subtype_mk _

lemma seed_mul (g k) : seed h (g*k) = seed h g * seed h k :=
  Subtype.ext (seed_op h g k)

lemma seed_inv (g) : seed h g⁻¹ = (seed h g)⁻¹ := by
  apply Subtype.ext
  exact Prod.ext rfl (by change ⇑(a g⁻¹⁻¹) = _; rw [inv_inv]; rfl)

instance : Group D where
  one := seed h 1
  mul_assoc _ _ _ := Subtype.ext rfl
  one_mul p := by
    change seed h 1 * p = p
    refine (dense h).induction_on p (isClosed_eq (by fun_prop) continuous_id) fun g => ?_
    rw [← seed_mul,one_mul]
  mul_one p := by
    change p * seed h 1 = p
    refine (dense h).induction_on p (isClosed_eq (by fun_prop) continuous_id) fun g => ?_
    rw [← seed_mul,mul_one]
  inv_mul_cancel p := by
    change p⁻¹ * p = seed h 1
    refine (dense h).induction_on p
      (isClosed_eq ((cinv h).mul continuous_id) continuous_const) fun g => ?_
    rw [← seed_inv, ← seed_mul,inv_mul_cancel]

instance : IsTopologicalGroup D where
  continuous_inv := cinv h

lemma compact (t : ∀ x, Tight (fun g => a g x)) : CompactSpace D := by
  apply isCompact_iff_compactSpace.mp
  choose s hs k using t
  have u := isCompact_univ_pi hs
  exact (u.prod u).of_isClosed_subset isClosed_closure
    (closure_minimal (range_subset_iff.mpr fun g => ⟨fun x _ => k x _,fun x _ => k x _⟩)
      (u.prod u).isClosed)


end Closing

open _root_.MeasureTheory

def Averaged (a : RAct G E) :=
  ∃ p : E →L[ℂ] E, (∀ x g, a g (p x) = p x) ∧
    (∀ x, (∀ g, a g x = x) → p x = x) ∧
    ∀ f : E →L[ℂ] ℂ, (∀ g x, f (a g x) = f x) → ∀ x, f (p x) = f x

variable [CompleteSpace E]

lemma average_aux (a : RAct G E)
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    (s : G → H) (hd : DenseRange s)
    (e : H → E → E) (cont : ∀ x, Continuous (e · x))
    (seed : ∀ g x, e (s g) x = a g x)
    (act : ∀ u g x, e (u * s g) x = a g (e u x))
    (bound : Bound (fun g => a g)) : Averaged a := by
  borelize H
  let μ := haarProb H
  have ia (x) : Integrable (e · x) μ :=
    (cont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ea (x y u) : e u (x+y) = e u x + e u y :=
    hd.induction_on u (isClosed_eq (cont _) ((cont _).add (cont _)))
      fun g => by simp [seed]
  have es (z : ℂ) (x u) : e u (z • x) = z • e u x :=
    hd.induction_on u (isClosed_eq (cont _) (continuous_const.smul (cont _)))
      fun g => by simp [seed]
  obtain ⟨c,hc⟩ := bound
  let l : E →ₗ[ℂ] E :=
    { toFun := fun x => ∫ u, e u x ∂μ
      map_add' := fun x y => by simp only [ea, integral_add (ia x) (ia y)]
      map_smul' := fun z x => by simp only [es,integral_smul,RingHom.id_apply] }
  have hl (x) : ‖l x‖ ≤ c * ‖x‖ := by
    have b (u) : ‖e u x‖ ≤ c * ‖x‖ :=
      hd.induction_on u (isClosed_le (cont x).norm continuous_const)
        fun g => by rw [seed]; exact (a g).le_of_opNorm_le (hc g) x
    change ‖∫ u, e u x ∂μ‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall b)
  refine ⟨l.mkContinuous c hl, fun x g => ?_,fun x hx => ?_,fun f hf x => ?_⟩
  · change a g (∫ u, e u x ∂μ) = ∫ u, e u x ∂μ
    rw [← (a g).integral_comp_comm (ia x)]
    simp only [← act]
    exact integral_mul_right_eq_self (e · x) (s g)
  · have b (u) : e u x = x :=
      hd.induction_on u (isClosed_eq (cont x) continuous_const) fun g => by rw [seed,hx]
    change (∫ u, e u x ∂μ) = x
    simp [b]
  · have b (u) : f (e u x) = f x :=
      hd.induction_on u (isClosed_eq (f.continuous.comp (cont x)) continuous_const)
        fun g => by rw [seed,hf]
    change f (∫ u, e u x ∂μ) = _
    rw [← f.integral_comp_comm (ia x)]
    simp [b]

open Closing

lemma average (a : RAct G E) (t : ∀ x, Tight (fun g => a g x)) : Averaged a := by
  obtain ⟨c,h⟩ := uniform fun x => (t x).bound
  let r : NNReal := ⟨c,(norm_nonneg _).trans (h 1)⟩
  have k : ∀ g, ‖a g‖ ≤ (r:ℝ) := h
  have := compact k t
  exact average_aux a (seed k) (dense k) (ev k) (cont_ev k)
    (fun _ _ => rfl) (fun _ _ _ => rfl) ⟨c,h⟩

def onZone (a : RAct G E) : RAct G a.zone where
  run g := (a g).restrict fun _ hx => a.zone_closed_under g hx
  start x := Subtype.ext (a.start x.val)
  step g k x := Subtype.ext (a.step g k x.val)

public theorem Tame.project {a : RAct G E} (h : a.Tame) :
    ∃ p : E →L[ℂ] E, (∀ x g, a g (p x) = p x) ∧
      (∀ x, (∀ g, a g x = x) → p x = x) ∧
      ∀ f : E →L[ℂ] ℂ, (∀ g x, f (a g x) = f x) → ∀ x ∈ a.zone, f (p x) = f x := by
  obtain ⟨r,t,fix⟩ := h
  let l := r.codRestrict a.zone fun x => (t x).bound
  have closed : IsClosed (a.zone : Set E) := by
    have he : (a.zone : Set E) = {x | r x = x} :=
      ext fun x => ⟨fix x,fun e => (show r x = x from e) ▸ (l x).prop⟩
    rw [he]; exact isClosed_eq r.continuous continuous_id
  have : CompleteSpace a.zone := closed.completeSpace_coe
  have orb (x : a.zone) : Tight (fun g => a.onZone g x) := by
    have u := t x.val
    rw [fix x.val x.prop] at u
    have e : (fun g => a.onZone g x) = fun g => l (a g x.val) :=
      funext fun g => Subtype.ext (fix _ (a.zone_closed_under g x.prop)).symm
    rw [e]; exact u.map l.continuous
  obtain ⟨p,b,pf,pn⟩ := average a.onZone orb
  refine ⟨a.zone.subtypeL.comp (p.comp l), fun x g => congrArg Subtype.val (b (l x) g),
    fun x hx => ?_, fun f hf x hx => ?_⟩
  · have xm : x ∈ a.zone := ⟨‖x‖,fun g => by simp [hx]⟩
    have e : l x = ⟨x,xm⟩ := Subtype.ext (fix x xm)
    change (p (l x)).val = x
    rw [e,pf ⟨x,xm⟩ (fun g => Subtype.ext (hx g))]
  · exact (pn (f.comp a.zone.subtypeL) (fun g z => hf g z.val) (l x)).trans
      (congrArg f (fix x hx))

/-- Detection of invariant functionals on fixed vectors. -/
public theorem Tame.detects {a : RAct G E} (h : a.Tame) (s : a.Spots)
    (f : E →L[ℂ] ℂ) (hf : ∀ g x, f (a g x) = f x)
    (hz : ∀ x, (∀ g, a g x = x) → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨p,k,_,n⟩ := h.project
  exact s f hf fun x hx => (n f hf x hx).symm.trans (hz _ (k x))

end OAI.NumberTheory.Langlands.HeckeLFunctions.RAct
