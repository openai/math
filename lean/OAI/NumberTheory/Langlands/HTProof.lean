module

public import OAI.NumberTheory.Langlands.PeriodGrade
public import OAI.ArithmeticGeometry.Langlands.HT

/-!
# Hodge–Tate comparison and filtered lift
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Module Function Filter Topology
open scoped TensorProduct

public theorem periodFilLift [PeriodRings] [PeriodRingModel] [Sen.TateH0] : PeriodFilLift := by
  constructor
  intro p hp G E _ _ _ i hi X hx n x h
  obtain ⟨m, hm⟩ := PT.exists_mem_fil x
  rcases le_total n m with hn | hn
  · exact ⟨0, Submodule.zero_mem _, by rw [sub_zero]; exact PT.fil_anti hn hm⟩
  induction n, hn using Int.leInduction with
  | base => exact ⟨0, Submodule.zero_mem _, by rwa [sub_zero]⟩
  | succ n _ ih =>
    obtain ⟨y, hy, he⟩ := ih (fun g => PT.fil_anti (show n ≤ n + 1 by omega) (h g))
    have hv : X.HTGrade i n (PT.lead p E X n (x - y)) := by
      intro g
      rw [FRep.diag_lead g he]
      have ht := PT.lead_zero (h g)
      rw [map_sub, sub_eq_zero] at ht
      rw [map_sub, hy g, map_sub, ht, ← map_sub]
    obtain ⟨z, hz, hez⟩ := hx.lift_grade hi hv
    refine ⟨y + z, Submodule.add_mem _ hy hz.1, ?_⟩
    rw [← sub_sub]
    exact (PT.lead_eq_zero (Submodule.sub_mem _ he hz.2)).mp
      (by rw [map_sub, hez, sub_self])

namespace FRep

open LinearAlgebra.Langlands

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {i : G →* Gp p}
    {X : FRep (QpBar p) G} {ι : Type} [Fintype ι]
    (b : Basis ι (QpBar p) X) (σ : Gp p)

local notation "k" => ℚ_[p]
local notation "E" => QpBar p
local notation "C" => Cp p
local notation "S" => QpBar p ⊗[ℚ_[p]] Cp p

private noncomputable def ev : PT k E X C →+ (ι → C) where
  toFun x j := barEval C σ (PT.coords b x j)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

private theorem ev_apply (x : PT k E X C) (j : ι) :
    ev b σ x j = barEval C σ (PT.coords b x j) := rfl

private theorem ev_rmul (a : C) (x : PT k E X C) :
    ev b σ (PT.rmul k E X a x) = a • ev b σ x := by
  funext j
  rw [ev_apply, PT.coords_rmul, map_mul, barEval_tmul, map_one, map_one, one_mul]
  rfl

private theorem ev_smul (a : E) (x : PT k E X C) :
    ev b σ (a • x) = algebraMap E C (σ a) • ev b σ x := by
  funext j
  have he : PT.coords b (a • x) = a • PT.coords b x :=
    map_smul ((PT.coords b).restrictScalars E) _ _
  rw [ev_apply, he, Pi.smul_apply, barEval_smul]
  rfl

private theorem ev_surjective : Surjective (ev b σ) := by
  intro v
  obtain ⟨x, hx⟩ := (PT.coords b).surjective (fun j => (1 : E) ⊗ₜ[k] v j)
  exact ⟨x, funext fun j => by rw [ev_apply, hx, barEval_tmul, map_one, map_one, one_mul]⟩

private theorem ev_diag [DecidableEq ι] [TopologicalSpace G] (hc : Continuous i)
    (x : PT k E X C) :
    ∀ᶠ g in 𝓝 1, ev b σ (X.diag (Cp.rep i) g x) =
      ((X.toMatrix b g).map (algebraMap E C ∘ σ)).mulVec (i g • ev b σ x) := by
  have he (s : S) : ∀ᶠ g in 𝓝 1,
      barEval C σ ((Cp.rep i g).baseChange E s) = i g • barEval C σ s := by
    induction s using TensorProduct.inductionOn with
    | add _ _ ih ih' =>
      filter_upwards [ih, ih'] with g hg hg'
      rw [map_add, map_add, hg, hg', map_add, smul_add]
    | tmul a c =>
      have ha : ∀ᶠ g in 𝓝 1, i g • σ a = σ a :=
        hc.tendsto 1 ((stabilizer_isOpen_of_isIntegral (K := k) (σ a)).mem_nhds
          (by rw [map_one]; exact one_smul _ _))
      filter_upwards [ha] with g hg
      rw [LinearMap.baseChange_tmul, barEval_tmul, barEval_tmul, smul_mul',
        Cp.smul_algebraMap, hg]
      rfl
  filter_upwards [eventually_all.mpr fun j => he (PT.coords b x j)] with g hg
  funext j
  rw [ev_apply, coords_diag]
  unfold Matrix.mulVec dotProduct
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hg]
  exact congrArg (· * (i g • ev b σ x) a) (barEval_algebraMap σ (X.toMatrix b g j a))

variable [PeriodRings] [PeriodRingFacts]
    {τ : fixedBase i →ₐ[ℚ_[p]] QpBar p} {n : ℤ}

local notation "lead" => PT.lead p E X

private theorem ev_zero (hσ : ∀ x, σ (τ x) = x)
    {τ' : fixedBase i →ₐ[k] E} (hne : τ' ≠ τ)
    {x : PT k E X (BdR p)}
    (hx : x ∈ X.DdRFiber i τ') (hf : x ∈ PT.fil p E X n) :
    ev b σ (lead n x) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, τ' c ≠ τ c := by
    by_contra! h
    exact hne (AlgHom.ext h)
  have he : PT.rmul k E X (BdR.base i c) x = τ' c • x := hx.2 c
  have he' := congrArg (ev b σ) (congrArg (lead n) he)
  rw [PT.lead_base _ hf, map_smul, ev_rmul, ev_smul] at he'
  by_contra hn
  rw [smul_left_inj hn] at he'
  apply hc
  apply σ.injective
  rw [hσ]
  exact (algebraMap E C).injective he'.symm

private theorem ev_span [Sen.TateH0] (hσ : ∀ x, σ (τ x) = x)
    (h : X.DRAdmissible i) (hi : IsOpen (Set.range i))
    {c : Basis ι E (X.DdRFiber i τ)} {d : ι → ℤ}
    (hd : Fitted (PT.fil p E X) c d) (P : Submodule C (ι → C))
    (hc : ∀ j, ev b σ (lead (d j) (c j)) ∈ P) (v : ι → C) : v ∈ P := by
  have one {n : ℤ} (x : X.DdRFiber i τ) (hf : x.val ∈ PT.fil p E X n) :
      ev b σ (lead n x) ∈ P := by
    rw [← c.sum_repr x, Submodule.coe_sum, map_sum, map_sum]
    refine P.sum_mem fun j _ => ?_
    rw [Submodule.coe_smul_of_tower, map_smul, ev_smul]
    rcases lt_trichotomy (d j) n with lt | eq | gt
    · rw [hd.vanishing x hf j lt, map_zero, map_zero, zero_smul]
      exact P.zero_mem
    · subst n
      exact P.smul_mem _ (hc j)
    · rw [PT.lead_zero (PT.fil_anti (show n + 1 ≤ d j by omega) (hd.mem j)), map_zero, smul_zero]
      exact P.zero_mem
  obtain ⟨x, rfl⟩ := ev_surjective b σ v
  refine h.gen_lead hi («C» := fun x => ev b σ x ∈ P) x (by simp) ?_
    (fun y z hy hz => by rw [map_add]; exact P.add_mem hy hz)
  intro m y hy a
  rw [ev_rmul]
  refine P.smul_mem _ ?_
  have := fixedBase.finite hi
  rw [← PT.sum_project (BdR.base i) y, map_sum, map_sum]
  refine P.sum_mem fun τ' _ => ?_
  let z := PT.project (BdR.base i) τ' y
  have hz : z ∈ X.DdRFil i m := PT.project_mem_of_stable (D := X.DdRFil i m)
    (BdR.base i)
    (fun a _ => base_mul_mem_DdRFil a) τ' hy
  have hz' : z ∈ X.DdRFiber i τ' := ⟨hz.1, PT.project_mem (BdR.base i) τ' y⟩
  by_cases e : τ' = τ
  · subst τ'
    exact one ⟨z, hz'⟩ hz.2
  · change ev b σ (lead m z) ∈ P
    rw [ev_zero b σ hσ e hz' hz.2]
    exact P.zero_mem

end FRep

open FRep

public theorem htComparison [PeriodRings] [PeriodRingFacts] [Sen.TateH0] :
    HTComparison := by
  constructor
  intro p _ G _ _ i hi hc X hx τ σ hσ ι _ _ b
  obtain ⟨c, d, hd, hl⟩ := hx.fitted hi τ b
  let y (j : ι) := PT.lead p (QpBar p) X (d j) (c j)
  let M : Matrix ι ι (Cp p) := Matrix.of (fun r j => ev b σ (y j) r)
  refine ⟨fun j => -d j, hl.symm, M, ?_, ?_⟩
  · rw [← Matrix.mulVec_surjective_iff_isUnit]
    exact ev_span b σ hσ hx hi hd M.mulVecLin.range (fun j =>
      ⟨Pi.single j 1, Matrix.mulVec_single_one M j⟩)
  · filter_upwards [eventually_all.mpr fun j => ev_diag b σ hc (y j)] with g hg
    refine Matrix.ext fun r j => ?_
    have hy : X.HTGrade i (d j) (y j) :=
      lead_grade ⟨(c j).prop.1, hd.mem j⟩
    have he := hg j
    rw [hy g, ev_rmul] at he
    rw [Matrix.mul_diagonal, mul_comm (M r j)]
    exact congrFun he.symm r

end OAI.NumberTheory.Langlands
