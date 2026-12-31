module

public import OAI.NumberTheory.Langlands.Near.Samples.Stages

/-!
# Disk towers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc Filter

structure Tower (p : ℕ) [Fact p.Prime] (X : Type) where
  root : ℕ → X → D p
  pow (i x) : (root (i+1) x)^p = root i x
  surj (i) : Function.Surjective (root i)

variable {p : ℕ} [Fact p.Prime]

lemma pull_pow (d : ℕ) ⦃a⦄ (ha : a ∈ analytic p) :
    Row.pull (fun x => x^d) a ∈ analytic p := by
  refine analytic_pull _ ?_ ha
  convert pow_mem (coord_mem p) d using 1
  ext; simp

namespace Tower

open ArithmeticGeometry.Langlands

variable {X : Type} (w : Tower p X)

lemma root_zero (n : ℕ) (x : X) : w.root n x ^ (p ^ n) = w.root 0 x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, w.pow, ih]

def step (i) := (analytic p).map (Row.pull (w.root i))

def scalar : Scalars X (Cp p) where
  carrier := {a | ∀ᶠ i in atTop, a ∈ w.step i}
  add_mem' hx hy := (hx.and hy).mono fun _ h => add_mem h.1 h.2
  mul_mem' hx hy := (hx.and hy).mono fun _ h => mul_mem h.1 h.2
  algebraMap_mem' k := Eventually.of_forall fun i => (w.step i).algebraMap_mem k

lemma mono_step : Monotone w.step := by
  refine monotone_nat_of_le_succ fun i => ?_
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨_,pull_pow p ha, ?_⟩
  ext; simp [w.pow]

lemma pull_mem (i) ⦃a⦄ (ha : a ∈ analytic p) :
    Row.pull (w.root i) a ∈ w.scalar :=
  (eventually_ge_atTop i).mono fun _ hi => w.mono_step hi ⟨a,ha,rfl⟩

def variableAt (i : ℕ) := Row.pull (w.root i) (coord p)

@[simp]
lemma variableAt_apply (i : ℕ) (x : X) : w.variableAt i x = (w.root i x : Cp p) := rfl

lemma var_mem (i) : w.variableAt i ∈ w.scalar := w.pull_mem i (coord_mem _)

lemma var_pow (i) : w.variableAt (i+1)^p = w.variableAt i := by
  ext x
  simp only [Row.pow_apply,variableAt_apply]
  rw [← w.pow i x]
  rfl

lemma var_norm (i) : ‖w.variableAt i‖ ≤ 1 :=
  Row.bound zero_le_one fun x => (w.root i x).property

open Polynomial

/-- Integral elements in the uniform closure can be approximated by integral polynomials. -/
lemma approximate {a} (ha : a ∈ w.scalar.topologicalClosure) (b : ‖a‖ ≤ 1)
    {r : ℝ} (rp : 0 < r) (ro : r ≤ 1) :
    ∃ (n : ℕ) (s : Finset ℕ) (c : ℕ → Cp p), (∀ i, ‖c i‖ ≤ 1) ∧
      ‖a - ∑ i ∈ s, c i • w.variableAt n ^ i‖ ≤ r := by
  obtain ⟨f,m,e⟩ := Metric.mem_closure_iff.mp ha r rp
  change (∀ᶠ i in atTop, f ∈ w.step i) at m
  obtain ⟨i,g,mg,rfl⟩ := m.exists
  rw [analytic,Algebra.adjoin_singleton_eq_range_aeval] at mg
  obtain ⟨_,⟨P,rfl⟩,e'⟩ := Metric.mem_closure_iff.mp mg r rp
  rw [dist_eq_norm_sub] at e e'
  change ‖a - Row.pull (w.root i) g‖ < r at e
  have gap : ‖a - Row.pull (w.root i) (aeval (coord p) P)‖ ≤ r :=
    NA.sub_trans_le e.le (by rw [← map_sub,Row.norm_pull (w.surj i)]; exact e'.le)
  have bound := NA.sub_le b (gap.trans ro)
  rw [sub_sub_cancel,Row.norm_pull (w.surj i)] at bound
  refine ⟨i,Finset.range (P.natDegree+1), P.coeff,
    fun j => (coord_control P j).trans bound, ?_⟩
  rwa [← aeval_algHom_apply,aeval_eq_sum_range] at gap

lemma roots [Nonempty X] : Roots p w.scalar (err p) := by
  intro a m b
  have pr := Fact.out (p:=p.Prime)
  obtain ⟨n,s,c,cb,gap⟩ := w.approximate
    (w.scalar.le_topologicalClosure m) b (err_pos p) (err_small p).le
  choose d de using fun i => IsAlgClosed.exists_pow_nat_eq (c i) pr.pos
  have db (i) : ‖d i‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ pr.ne_zero zero_le_one
    rw [← norm_pow, de, one_pow]; exact cb i
  let u i := d i • w.variableAt (n+1) ^ i
  have un i : ‖u i‖ ≤ 1 := by
    unfold u
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (db i)).trans (tidy_pow (w.var_norm _) _)
  refine ⟨∑ i ∈ s, u i,
    w.scalar.sum_mem (fun _ _ => w.scalar.smul_mem (pow_mem (w.var_mem _) _) _),
    NA.sum_le zero_le_one (fun _ _ => un _), NA.sub_trans_le gap ?_⟩
  have eq i : c i • w.variableAt n ^ i = u i ^ p := by
    unfold u
    rw [smul_pow,de, ← pow_mul, mul_comm i,pow_mul,w.var_pow]
  simp_rw [eq]
  rw [norm_sub_rev]
  exact dream p _ _ (fun _ _ => un _)

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (S : DiskSamples p H)

def top : Samples w.scalar H := S.pull (w.root 0) (w.pull_mem _)

def stage (n : ℕ) : DiskSamples p H := S.pull _ (pull_pow (p^n))

omit [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
private lemma comp_stage (n) (f : Column (D p) H (Cp p)) :
    changeBase (w.root n) (changeBase (fun x => x^(p^n)) f) = changeBase (w.root 0) f := by
  ext; simp [root_zero]

lemma of_stage (n) {f} (m : f ∈ (stage S n).A) :
    changeBase (w.root n) f ∈ (w.top S).A := by
  apply S.pull_induction _ (pull_pow _) m
  · intro g h
    rw [comp_stage]
    exact S.mem_pull _ (w.pull_mem _) h
  · exact fun _ h => (w.top S).lift (w.pull_mem n h)
  · intro _ _ h k; rw [map_mul]; exact mul_mem h k
  · intro _ _ h k; rw [map_add]; exact add_mem h k

lemma descend {f} (m : f ∈ (w.top S).A) :
    ∀ᶠ n in atTop, f ∈ (stage S n).A.map (changeBase (w.root n)) := by
  apply S.pull_induction _ (w.pull_mem _) m
  · exact fun g h => Eventually.of_forall fun n =>
      ⟨_, S.mem_pull _ (pull_pow _) h, comp_stage ..⟩
  · intro a h
    change (∀ᶠ n in atTop, a ∈ w.step n) at h
    filter_upwards [h] with n hn
    obtain ⟨b,hb,rfl⟩ := hn
    exact ⟨_,(stage S n).lift hb,rfl⟩
  · exact fun _ _ h k => (h.and k).mono fun _ p => mul_mem p.1 p.2
  · exact fun _ _ h k => (h.and k).mono fun _ p => add_mem p.1 p.2

lemma staged : (w.top S).Staged := by
  intro J _ F m
  obtain ⟨n,h⟩ := (eventually_all.mpr (fun i => w.descend S (m i))).exists
  exact ⟨_, _, w.surj n, fun _ => w.of_stage S n, h⟩

end Tower

variable {X : Type} {R : Scalars X (Cp p)}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

structure Purity (S : Samples R H) : Prop where
  almost (U : Levels H) [DecidableEq (Cell U)] : (S.atLevel U).Almost
  roots : Roots p R (err p)

lemma Tower.purity [DiskLaw] [Nonempty X] (w : Tower p X) (S : DiskSamples p H)
    (h : Beats p H) : Purity (w.top S) where
  almost U := by
    intro _
    have st : ((w.top S).atLevel U).Staged :=
      Samples.Staged.quotient (w.staged S) (code U) (continuous_code _) (code_surj _)
    exact st.almost (h U) w.roots
  roots := w.roots

end OAI.NumberTheory.Langlands.Near
