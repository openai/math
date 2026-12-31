module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program.Performance

/-!
# Larger windows, uniform in the evaluation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Program

open CategoryTheory.Langlands
open Filter PressureStat
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {j : Program f U l y}

omit [GenericKit] [Serre.Available] in
private lemma rk_budget {α : Type*} [CompleteLattice α] [Ranked α] [CutOK α]
    {ι : Type*} (a : Finset ι) (r : ι → α) {b : ℝ} (h : ∀ x, rk (r x) ≤ b) :
    rk (a.sup r) ≤ a.card * b := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [Finset.sup_insert,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    refine le_trans ?_ (add_le_add (h i) ih)
    rw [← rk_sup_add_rk_inf]
    exact le_add_of_nonneg_right (rk_nonneg _)

variable [U.CI] [Nonempty f.Single]

omit [Serre.Available] in
lemma rate_boxed (hv : j.Valid) (a : j.Sample) :
    ∀ᶠ i in U.f, ∀ d : ℝ, 0 < d → Boxed (j.rate a i d) := by
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  have h : ∀ᶠ i in U.f, ∀ e : f.Single, ∀ x,
      rk ((j.cap (fun _ => e)).cut i x) ≤ n i * j.mass i := by
    refine U.eventually_forall.mpr (fun e => ?_)
    obtain ⟨k,hk⟩ := (hv e).cut_le
    filter_upwards [hk,(tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop k)]
      with i hi le x
    exact (hi x).trans (mul_le_mul_of_nonneg_right le (j.mass_pos i).le)
  filter_upwards [h] with i hi d hd
  refine ⟨0, ((a i).card * (d * (n i * j.mass i))) / (d * j.unit i),fun e => ?_⟩
  have pos := (mul_pos hd ((j.cap (fun _ => e)).unit_pos i)).le
  refine ⟨div_nonneg (rk_nonneg _) pos, div_le_div_of_nonneg_right (rk_budget _ _ ?_) pos⟩
  intro x
  rw [rk_genRed,max_eq_left hd.le]
  exact mul_le_mul_of_nonneg_left (hi e x) hd.le

variable {hv : j.Valid} {w : ℝ}

theorem saturates_grows
    (hh : ∀ t : ℝ, 0 < t → Plays hv (fun _ => t) (fun _ => t))
    (full : ∀ t : ℝ, 0 < t → ∀ e, value hv (fun _ => t) e = t * w) :
    (∀ m, j.Saturates m w) ∧ j.Grows w := by
  refine ⟨fun m c hc => ⟨(hh c hc).regular m, (hh c hc).reports.eq_const m (full c hc)⟩, ?_⟩
  intro c hc ε hε
  obtain ⟨a,ha⟩ := (hh c hc).reports.uniform_gt (c := (w - ε) * c) (fun e => by
    rw [full c hc, mul_comm]
    exact mul_lt_mul_of_pos_left (sub_lt_self w hε) hc)
  refine ⟨_, a.prop, ?_⟩
  filter_upwards [j.v.wide c, rate_boxed hv a.val, ha] with i hw box le d hd
  have b := box d ((mul_pos (j.v.width_pos i) hc).trans_le hd)
  refine ⟨b,fun m => ?_⟩
  have z : Boxed (fun _ : f.Single => 0) := ⟨0,0,fun _ => ⟨le_rfl,le_rfl⟩⟩
  have h := m.sub_le (c := -(w-ε)) z b (fun e => by
    rw [zero_sub, neg_le_neg_iff]
    exact le_trans ((le_div_iff₀ hc).mpr (le e).le)
      ((j.cap (fun _ => e)).cost_div_le_rate j.v a.val hc hw hd))
  simpa only [Statistic.zero,zero_sub,neg_le_neg_iff] using h

end OAI.NumberTheory.Langlands.LatticeModifications.Program
