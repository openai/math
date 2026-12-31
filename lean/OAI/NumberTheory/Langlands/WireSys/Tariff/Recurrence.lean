module

public import OAI.NumberTheory.Langlands.WireSys.Quoted

/-!
# Uniform cost recurrence

Part of the P2 cocycle continuation. Reduction of uniform tightness to a
rigidity implication along sequences. In the application, there are
edges connecting all integer times (indices here are minus the times),
and `edge` selects a particular event. Rigidity: for sequences of edges
from zero, and at any scale tending to infinity, to show all events
have vanishing fee, it's enough to find an anchor with *this one* event
on each edge to the endpoints approximable, at some small fixed error,
with vanishing fee.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Tariff

open Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C}

/-- Fee-scale tightness with fixed error. Used to select anchors. -/
def CheapApprox (P : S.Tariff) {X} (l : Filter ℕ)
    (b : ℕ → ℝ) (η : ℝ) (x : ℕ → S.pred X) : Prop :=
  ∃ z : ℕ → S.pred X, (∀ n, dist (x n) (z n) ≤ η) ∧
    Tendsto (fun n ↦ (P.fees (b n)).fee (z n)) l (𝓝 0)

variable (P : S.Tariff)

/-- Approximation assumption at each scale, used in lieu of quoting data. -/
def Refinable : Prop :=
  ∀ {X} (x : S.pred X) (t s : ℝ), ∃ y, dist x y ≤ (P.fees t).fee x ∧
    (P.fees s).fee y ≤ Real.exp (t-s) * (P.fees t).fee x

lemma refinable (P : S.Quoted) : P.Refinable :=
  fun x t s ↦ ⟨_, P.dist_win_le t x, P.win_bound t s x⟩

section
variable {X : C} {l : Filter ℕ}

lemma cheapApprox_stride (hp : P.Refinable)
    (b : ℕ → ℝ) {d : ℕ → ℕ} (hd : Tendsto d l atTop)
    {η : ℝ} (x : ℕ → S.pred X)
    (h : ∀ n, (P.fees (b n - d n)).fee (x n) ≤ η) :
    P.CheapApprox l b η x := by
  choose z hz hz' using fun n ↦ hp (x n) (b n - d n) (b n)
  refine ⟨z, fun n ↦ (hz n).trans (h n), ?_⟩
  have ht : Tendsto (fun n ↦ Real.exp (-(d n : ℝ)) * η) l (𝓝 0) := by
    have hdn : Tendsto (fun n ↦ (d n : ℝ)) l atTop :=
      tendsto_natCast_atTop_atTop.comp hd
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdn).mul_const η
  refine squeeze_zero (fun n ↦ (P.fees _).fee.nonneg _) (fun n ↦ (hz' n).trans ?_) ht
  rw [sub_right_comm, sub_self, zero_sub]
  exact mul_le_mul_of_nonneg_left (h n) (Real.exp_nonneg _)

lemma cheapApprox_self (b : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η) {x : ℕ → S.pred X}
    (h : Tendsto (fun n ↦ (P.fees (b n)).fee (x n)) l (𝓝 0)) :
    P.CheapApprox l b η x := ⟨x, fun _ ↦ by rwa [dist_self], h⟩

variable (l) (edge : ℕ → ℕ → S.pred X)


/-- Recovery of targets, given two anchor edges. In the application, `l`
will be a free ultrafilter. -/
def Recovers (η : ℝ) (x : ℕ → S.pred X) : Prop :=
  ∀ (b : ℕ → ℝ), Tendsto b l atTop →
  ∀ (u m : ℕ → ℕ),
    P.CheapApprox l b η (fun i ↦ edge (u i) 0) →
    P.CheapApprox l b η (fun i ↦ edge (u i) (m i)) →
    Tendsto (fun i ↦ (P.fees (b i)).fee (x (m i))) l (𝓝 0)

/-- Edge fee scaling under translation. -/
def Scales : Prop :=
  ∀ (i j : ℕ) (t : ℝ), (P.fees (t-i)).fee (edge i (i+j)) =
    (P.fees t).fee (edge 0 j)

private lemma first_bad (hs : P.Scales edge) (ε : ℝ) (hε : 0 < ε)
    (hbad : ∀ t, ∃ m, ε < (P.fees t).fee (edge 0 m)) (d : ℕ) (hd : 0 < d) :
    ∃ (t : ℝ) (m : ℕ), d ≤ t ∧ ε < (P.fees t).fee (edge 0 m) ∧
      (P.fees (t-d)).fee (edge d 0) ≤ ε ∧
      (P.fees (t-d)).fee (edge d m) ≤ ε := by
  classical
  -- Choose a large scale which controls the first d targets
  -- and also the anchor-to-zero edge.
  have hall : ∀ᶠ t in atTop, ∀ i ∈ Finset.range d, (P.fees t).fee (edge 0 i) ≤ ε := by
    apply (eventually_all_finset _).mpr
    exact fun _ _ ↦ (P.decay _).eventually_le_const hε

  have hd0 : ∀ᶠ t in atTop, (P.fees (t-d)).fee (edge d 0) ≤ ε := by
    simp_rw [sub_eq_add_neg]
    exact ((P.decay (edge d 0)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_id)).eventually_le_const hε
  obtain ⟨t, ht, ht0, ht'⟩ :=
    ((eventually_ge_atTop (d : ℝ)).and (hd0.and hall)).exists
  let m := Nat.find (hbad t)
  have hm : ε < (P.fees t).fee (edge 0 m) := Nat.find_spec (hbad t)
  refine ⟨t, m, ht, hm, ht0, ?_⟩
  have hmd : d ≤ m := le_of_not_gt fun h ↦ hm.not_ge (ht' _ (Finset.mem_range.mpr h))
  rw [← Nat.add_sub_of_le hmd, hs]
  exact le_of_not_gt (Nat.find_min (hbad t) (show m - d < m by omega))

/-- Uniform tightness, all times at one scale. -/
def UniformTight (x : ℕ → S.pred X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t, ∀ m, (P.fees t).fee (x m) ≤ ε

variable {P l edge}

lemma UniformTight.tight {x : ℕ → S.pred X} (h : P.UniformTight x) (m : ℕ → ℕ) :
    P.Tight l (fun i ↦ x (m i)) := by
  intro ε hε
  obtain ⟨t, ht⟩ := h ε hε
  exact ⟨t, .of_forall fun _ ↦ ht _⟩

variable [l.NeBot]


lemma recurrence_self (hp : P.Refinable) (hl : l ≤ atTop)
    (hs : P.Scales edge) {η : ℝ} (hη : 0 < η)
    (hc : P.Recovers l edge η (edge 0)) : P.UniformTight (edge 0) := by
  intro δ hδ
  by_contra! hfail
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  have hb : ∀ t, ∃ m, ε < (P.fees t).fee (edge 0 m) := by
    intro t
    obtain ⟨m, hm⟩ := hfail t
    exact ⟨m, (min_le_left ..).trans_lt hm⟩
  let d : ℕ → ℕ := fun i ↦ i+1
  choose b m ht hm h0 hw using fun i ↦ P.first_bad edge hs ε hε hb (d i) (Nat.succ_pos _)
  have hd : Tendsto d l atTop := tendsto_atTop_mono (fun i ↦ Nat.le_succ i)
    (tendsto_id.mono_left hl)
  have ht' : Tendsto b l atTop := tendsto_atTop_mono ht (tendsto_natCast_atTop_atTop.comp hd)
  have hr := hc b ht' d m
    (P.cheapApprox_stride hp b hd _ (fun n ↦ (h0 n).trans (min_le_right ..)))
    (P.cheapApprox_stride hp b hd _ (fun n ↦ (hw n).trans (min_le_right ..)))
  obtain ⟨i, hi⟩ := (hr.eventually_le_const hε).exists
  exact (hm i).not_ge hi

lemma Recovers.uniform (hl : l ≤ atTop) (he : P.UniformTight (edge 0))
    {η : ℝ} {x} (hc : P.Recovers l edge η x) (hη : 0 ≤ η) : P.UniformTight x := by
  intro ε hε
  by_contra! hfail
  let b : ℕ → ℝ := fun i ↦ i
  have hb : Tendsto b l atTop := tendsto_natCast_atTop_atTop.mono_left hl
  choose m hm using fun i ↦ hfail (b i)
  have hcheap (k : ℕ → ℕ) : P.CheapApprox l b η (fun i ↦ edge 0 (k i)) :=
    P.cheapApprox_self b hη ((he.tight k).tendsto hb)
  have hr := hc b hb (fun _ ↦ 0) m (hcheap (fun _ ↦ 0)) (hcheap m)
  obtain ⟨i, hi⟩ := (hr.eventually_le_const hε).exists
  exact (hm i).not_ge hi

end
end OAI.NumberTheory.Langlands.WireSys.Tariff
