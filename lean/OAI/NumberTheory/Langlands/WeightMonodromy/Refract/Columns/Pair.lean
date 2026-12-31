module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Detection
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Powers
import OAI.NumberTheory.Langlands.TensorBase

/-!
# Fiberwise pairing
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

variable [PeriodRings] [PeriodRingFacts] {i : G →* Gp p} {Y : FRep E G}

open TensorBase

local notation "k" => ℚ_[p]
local notation "K" => fixedUnram i
local notation "B" => BSt p
local notation "S" => E ⊗[k] B

local notation "J" => Algebra.TensorProduct.map (AlgHom.id E E) (BSt.base i)

variable (hi : IsOpen (Set.range i)) (σ τ : Emb i E)

/- Idempotents. Cf. TensorBase.proj etc., which assume algebraic
closure there. Here we have splitting by `factors` instead. -/

open Classical in
def idem : E ⊗[k] K :=
  ((factors hi σ).2 (fun τ => if τ = σ then 1 else 0)).choose

open Classical in
lemma eval_idem :
    evalAlg τ (idem hi σ) = if τ = σ then 1 else 0 := by
  unfold idem
  exact congrFun ((factors hi σ).2 (fun τ => if τ = σ then 1 else 0)).choose_spec τ

include σ in
lemma sum_idem [Fintype (Emb i E)] : ∑ τ : Emb i E, idem hi τ = 1 := by
  classical
  apply (factors hi σ).1
  funext τ
  change evalAlg τ _ = evalAlg τ _
  simp [eval_idem]

private lemma mul_idem (r : E ⊗[k] K) : r * idem hi σ = evalAlg σ r • idem hi σ := by
  classical
  apply (factors hi σ).1
  funext τ
  change evalAlg τ _ = evalAlg τ _
  rw [map_mul, map_smul, eval_idem]
  split
  · subst τ; rfl
  · simp

private lemma fix (x : fiber i Y σ) :
    J (idem hi σ) • x.val.val = x.val.val := by
  classical
  rw [PT.smul_fiber (x := x.val.val) _ x.prop, eval_idem, ite_eq_left rfl, one_smul]

private lemma project (y : Y.DSt i) :
    ∃ x : fiber i Y σ, x.val.val = J (idem hi σ) • y.val := by
  refine ⟨⟨⟨_, ?_⟩, ?_⟩, rfl⟩
  · generalize idem hi σ = r
    induction r using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, add_smul]; exact Submodule.add_mem _ h h'
    | tmul =>
      rw [Algebra.TensorProduct.map_tmul, PT.tmul_smul]
      exact Submodule.smul_mem _ _ ((BSt.action i).rmul_mem_periods _
        ((BSt.regular hi).fixed _) y.prop)
  · intro a
    change PT.rmul k E Y _ (J (idem hi σ) • y.val) = σ a • (J (idem hi σ) • y.val)
    rw [← PT.one_tmul_smul,
        show (1 : E) ⊗ₜ[k] BSt.base i a = J (1 ⊗ₜ[k] a) from rfl, ← mul_smul, ← map_mul,
        mul_idem, evalAlg_tmul, one_mul, map_smul, smul_assoc]

include hi in
lemma dual_off (x : fiber i Y.dual σ) (y : fiber i Y τ) (h : σ ≠ τ) :
    PT.dual x.val.val y.val.val = 0 := by
  classical
  rw [← fix hi τ y, map_smul, ← LinearMap.smul_apply, ← map_smul,
      PT.smul_fiber (x := x.val.val) _ x.prop, eval_idem, ite_eq_right h, zero_smul, map_zero,
      LinearMap.zero_apply]

lemma evalLift_exists : ∃ f : Dual E S, ∀ z, f (J z) = evalAlg σ z := by
  obtain ⟨L, h⟩ := (BSt.base i).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (BSt.base i).injective)
  refine ⟨(evalAlg σ).toLinearMap ∘ₗ L.baseChange E, fun z => congrArg (evalAlg σ) ?_⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | tmul a b =>
    have hb : L (BSt.base i b) = b := LinearMap.congr_fun h b
    rw [Algebra.TensorProduct.map_tmul, LinearMap.baseChange_tmul, hb, AlgHom.id_apply]

def evalLift : Dual E S := (evalLift_exists σ).choose

variable (Y) in
def pair : fiber i Y.dual σ →ₗ[E] Dual E (fiber i Y σ) :=
  (((PT.dual.toLinearMap.restrictScalars₁₂ E E).compr₂ (evalLift σ)).compl₁₂
    ((Y.dual.DSt i).subtype ∘ₗ (fiber i Y.dual σ).subtype)
    ((Y.DSt i).subtype ∘ₗ (fiber i Y σ).subtype))

include hi in
lemma value (x : fiber i Y.dual σ) (y : fiber i Y σ) :
    ∃ z, J z = PT.dual x.val.val y.val.val ∧ evalAlg σ z = pair Y σ x y := by
  let w := PT.dual x.val.val y.val.val
  have (g : G) : (BSt.rep i g).baseChange E w = w := by
    unfold w
    rw [← Y.dual_diag (BSt.action i), x.val.prop g, y.val.prop g]
  have hr : w ∈ (J).range := by
    obtain ⟨s, hs⟩ := (eventually_sum_coeff (Free.chooseBasis k E) w).exists
    rw [← hs]
    refine Subalgebra.sum_mem _ fun a _ => ?_
    obtain ⟨b, hb⟩ := (BSt.regular hi).const (x := coeff ((Free.chooseBasis k E).coord a) w)
      fun g => by rw [← coeff_naturality, this]
    rw [← hb]
    exact ⟨(Free.chooseBasis k E) a ⊗ₜ[k] b, rfl⟩
  obtain ⟨z, hz⟩ := hr
  refine ⟨z, hz, ?_⟩
  change J z = w at hz
  change _ = evalLift σ w
  rw [← hz]
  exact ((evalLift_exists σ).choose_spec z).symm

lemma value_idem (x : fiber i Y.dual σ) (y : fiber i Y σ) :
    PT.dual x.val.val y.val.val = pair Y σ x y • J (idem hi σ) := by
  obtain ⟨z, hz, h⟩ := value hi σ x y
  rw [← h, ← map_smul, ← mul_idem, map_mul, hz, mul_comm, ← smul_eq_mul,
      ← map_smul, fix]

include hi in
lemma smallFiber : FiniteDimensional E (fiber i Y σ) := by
  have := Y.finiteDSt hi
  infer_instance

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma left (ho : IsOpenMap i) (hy : Y.PotStAdmissible i) :
    Function.Injective (pair Y σ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx =>
    Subtype.ext (detect_left ho hy _ fun y => ?_)
  obtain ⟨y', hy'⟩ := project ho.isOpen_range σ y
  have hz := value_idem ho.isOpen_range σ x y'
  rw [hx, LinearMap.zero_apply, zero_smul, hy', map_smul, ← LinearMap.smul_apply,
      ← map_smul, fix] at hz
  exact hz

private lemma right (ho : IsOpenMap i) (hy : Y.dual.PotStAdmissible i) :
    Function.Injective (pair Y σ).flip := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy0 =>
    Subtype.ext (detect_right ho hy _ fun x => ?_)
  obtain ⟨x', hx'⟩ := project ho.isOpen_range σ x
  have hz := value_idem ho.isOpen_range σ x' y
  rw [show pair Y σ x' y = 0 from LinearMap.congr_fun hy0 x', zero_smul,
      hx', map_smul, LinearMap.smul_apply, ← map_smul, fix] at hz
  exact hz

-- Abstract over additive monoids here (defeq cost).
omit [PeriodRings] [PeriodRingFacts] in
private lemma perf {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y] [Module E X] [Module E Y]
    [Module.Finite E X] [Module.Finite E Y] (f : X →ₗ[E] Dual E Y)
    (hx : Function.Injective f) (hy : Function.Injective f.flip) : Function.Bijective f := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup E
  let : AddCommGroup Y := Module.addCommMonoidToAddCommGroup E
  have h : finrank E X = finrank E (Dual E Y) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := f) hx)
      (by simpa using LinearMap.finrank_le_finrank_of_injective (f := f.flip) hy)
  exact ⟨hx, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) h).mp hx⟩

lemma perfect (ho : IsOpenMap i) (hy : Y.PotStAdmissible i) (hd : Y.dual.PotStAdmissible i) :
    Function.Bijective (pair Y σ) := by
  exact @perf E _ (fiber i Y.dual σ) (fiber i Y σ) _ _ _ _
    (smallFiber (Y := Y.dual) ho.isOpen_range σ) (smallFiber (Y := Y) ho.isOpen_range σ)
    (pair Y σ) (left σ ho hy) (right (Y := Y) σ ho hd)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
