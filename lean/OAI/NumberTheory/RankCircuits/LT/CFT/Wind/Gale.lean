module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Bill
import Mathlib.Topology.Algebra.Group.Units

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma bill_zero_rows {x : Ide K} :
    bill x = 0 ↔ ∀ r, x.val r ∈ B.int K r ∧ x⁻¹.val r ∈ B.int K r := by
  constructor
  · rintro h (_|p)
    · simp
    exact (fee_pair _).mpr fun v => (bill_zero ..).mp (by rw [h]; rfl)
  · exact fun h => div_ext fun p v =>
      (bill_zero ..).mpr ((fee_pair _).mp (h (some p)) v)

private lemma inv_tip {A : Type} [Group A] [TopologicalSpace A] [ContinuousInv A] :
    Tendsto Inv.inv (𝓝 (1 : A)) (𝓝 1) := by simpa using continuous_inv.tendsto (1 : A)

lemma bill_flat : ∀ᶠ x : Ide K in 𝓝 1, bill x = 0 := by
  have v : ∀ᶠ x : Ide K in 𝓝 1, ∀ r, x.val r ∈ B.int K r :=
    (Units.continuous_val.tendsto (1 : Ide K))
      ((Ade.open_box (K := K) (fun r => B.int K r) (fun _ => B.int_open) (by simp)).mem_nhds
        (fun r => by simp))
  filter_upwards [v, (inv_tip.eventually v)] with x hx hy
  exact bill_zero_rows.mpr fun r => ⟨hx r, hy r⟩

lemma calm {S : Parcel} :
    ∀ᶠ x : Ide K in head S, Away (over K S) (bill x) := by
  refine (eventually_all_finset _).mpr ?_
  refine all_v (fun p v hv => ?_)
  have hp : p ∈ S := by simpa using hv
  let U := (B.int K (some p) : Set (B K (some p)))
  have uu : ∀ᶠ y : (B K (some p))ˣ in 𝓝 1, y.val ∈ U :=
    (Units.continuous_val.tendsto _) (B.int_open.mem_nhds (one_mem _))
  filter_upwards [(head_some hp).eventually (uu.and (inv_tip.eventually uu))]
    with x hx
  exact (bill_zero ..).mpr ((fee_pair _).mp ⟨hx.1, hx.2⟩ v)

lemma gale_le :
    (⨅ S, head (K:=K) S) ⊓ 𝓟 {x | bill x = 0} ≤ 𝓝 1 := by
  let l := (⨅ S, head (K:=K) S) ⊓ 𝓟 {x | bill x = 0}
  have row (r) : Tendsto (Ade.getU r) l (𝓝 1) := by
    obtain ⟨S,h⟩ : ∃ S, r ∈ runs S := by
      cases r with
      | none => exact ⟨∅, runs_none⟩
      | some p => exact ⟨{p}, runs_some.mpr (by simp)⟩
    exact (head_get h).mono_left (inf_le_left.trans (iInf_le _ _))
  have tail := tendsto_fst (f:=l) (g:=cofinite (α:=Row)) |>.eventually
    (le_principal_iff.mp inf_le_right)
  rw [← tendsto_id', Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds ?_ ?_
  · refine Ade.tendsto.mpr ⟨fun r => ?_, tail.mono fun _ h => (bill_zero_rows.mp h _).1⟩
    rw [show (Units.val (1 : Ide K)).ap r = 1 by simp]
    exact (Units.continuous_val.tendsto _).comp (row r)
  · refine (MulOpposite.continuous_op.tendsto _).comp
      (f:= fun x : Ide K => x⁻¹.val) ?_
    refine Ade.tendsto.mpr ⟨fun r => ?_, tail.mono fun _ h => (bill_zero_rows.mp h _).2⟩
    rw [show (Units.val ((1 : Ide K)⁻¹)).ap r = 1 by simp]
    exact (Units.continuous_val.tendsto _).comp (inv_tip.comp (row r))

lemma gale {P : Ide K → Prop} (h : ∀ᶠ x in 𝓝 1, P x) :
    ∀ᶠ S in atTop, ∀ᶠ x in head S, bill x = 0 → P x := by
  obtain ⟨S,hS⟩ := (mem_iInf_of_directed head_anti.directed_ge _).mp
    (mem_inf_principal.mp (gale_le h))
  exact (eventually_ge_atTop S).mono fun _ e => head_anti e hS

lemma dodge {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ S : Parcel in atTop, ∀ p ∉ S, P p := by
  obtain ⟨S,hS⟩ := off_finset h
  exact (eventually_ge_atTop S).mono fun _ e _ hp => hS _ (fun m => hp (e m))

lemma late_clear (K : Type) [Field K] [NumberField K] :
    ∀ᶠ S in atTop, ClearSky K S :=
  dodge (glassy K)
