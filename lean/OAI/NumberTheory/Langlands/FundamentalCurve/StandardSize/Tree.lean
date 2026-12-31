module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Order.Zorn
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A complete metric space locally containing copies of X can code sequences in X
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize


open Metric Set Filter Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private theorem quantize (d : ℝ) (hd : 0 < d) :
    ∃ q : X → X, (∀ x, dist x (q x) ≤ d) ∧ (∀ x y, q x ≠ q y → d < dist (q x) (q y)) := by
  let S : Set (Set X) := {s | s.Pairwise fun x y => d < dist x y}
  obtain ⟨s,-,hs⟩ := zorn_subset_nonempty S (by
      intro c hc h _
      refine ⟨⋃₀ c, ?_, fun _ => subset_sUnion_of_mem⟩
      rintro x ⟨i,hi,hx⟩ y ⟨j,hj,hy⟩
      obtain ⟨_,hk,hi,hj⟩ := h.directedOn _ hi _ hj
      exact hc hk (hi hx) (hj hy)) ∅ (by simp [S])
  have sep := (mem_ofPred.mp hs.1)
  have near (x : X) : ∃ y ∈ s, dist x y ≤ d := by
    by_contra! h
    have hi : insert x s ∈ S := sep.insert fun y hy _ =>
      ⟨h y hy, by rw [dist_comm]; exact h y hy⟩
    have hx : x ∈ s := hs.2 hi (subset_insert ..) (mem_insert _ _)
    exact hd.le.not_gt (by simpa using h x hx)
  choose q hq h using near
  exact ⟨q,h,fun x y => sep (hq x) (hq y)⟩

private structure Cell (Y : Type*) where
  center : Y
  r : ℝ
  pos : 0 < r

private def Cell.set (C : Cell Y) := closedBall C.center C.r

variable (h : ∀ (y : Y) (r : ℝ), 0 < r → ∃ (f : X → Y) (c : ℝ), 0 < c ∧
  (∀ x, dist (f x) y ≤ r) ∧ (∀ x x', dist (f x) (f x') = c * dist x x'))

include h in
private theorem split (d b : ℝ) (hd : 0 < d) (hb : 0 < b) (C : Cell Y) :
    ∃ child : X → Cell Y,
      (∀ x, (child x).r ≤ b ∧ (child x).set ⊆ C.set) ∧
      ∀ x x' p, p ∈ (child x).set → p ∈ (child x').set →
        child x = child x' ∧ dist x x' ≤ 2*d := by
  obtain ⟨q,hq,sep⟩ := quantize (X := X) d hd
  obtain ⟨f,c,hc,hf,hg⟩ := h C.center (C.r/2) (half_pos C.pos)
  let e := min (c*d/2) (min b (C.r/2))
  have he : 0 < e := by unfold e; have := C.pos; positivity
  have a : e ≤ c*d/2 := min_le_left ..
  obtain ⟨v,w⟩ : e ≤ b ∧ e ≤ C.r/2 := le_min_iff.mp (min_le_right ..)
  refine ⟨fun x => ⟨f (q x),e,he⟩, fun x =>
    ⟨v, closedBall_subset_closedBall' ((add_le_add w (hf (q x))).trans (add_halves _).le)⟩, ?_⟩
  intro x y p hp hq'
  change dist p (f (q x)) ≤ e at hp
  change dist p (f (q y)) ≤ e at hq'
  have eq : q x = q y := by
    by_contra ne
    have : c * d < dist (f (q x)) (f (q y)) := by
      rw [hg]; exact mul_lt_mul_of_pos_left (sep x y ne) hc
    rw [dist_comm] at hp
    linarith [dist_triangle (f (q x)) p (f (q y))]
  refine ⟨by simp only [eq], (dist_triangle x (q x) y).trans ?_⟩
  rw [two_mul]
  exact add_le_add (hq x) (by rw [eq, dist_comm]; exact hq y)

private def δ (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
private theorem pos (n : ℕ) : 0 < δ n := by unfold δ; positivity
private theorem lim : Tendsto (fun n => 2*δ n) atTop (𝓝 0) := by
  have a : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using a.const_mul 2

private theorem limit_cell [CompleteSpace Y] (C : ℕ → Cell Y)
    (r : ∀ n, (C n).r ≤ δ n) (ant : ∀ n, (C (n+1)).set ⊆ (C n).set) :
    ∃ p, ∀ n, p ∈ (C n).set := by
  suffices (⋂ n, (C n).set).Nonempty by exact ⟨_, mem_iInter.mp this.some_mem⟩
  refine nonempty_iInter_of_nonempty_biInter (fun _ => isClosed_closedBall)
    (fun _ => isBounded_closedBall) (fun N => ?_) ?_
  · have m : Antitone (fun n => (C n).set) := antitone_nat_of_succ_le ant
    exact ⟨(C N).center, mem_iInter₂.mpr fun n hn =>
      m hn (mem_closedBall_self (C N).pos.le)⟩
  · exact squeeze_zero (fun _ => diam_nonneg) (fun n =>
      (diam_closedBall (C n).pos.le).trans
        (mul_le_mul_of_nonneg_left (r n) (by norm_num))) lim

include h in
/-- If Y is complete nonempty and contains a rescaled isometric copy of X in
every positive-radius closed ball, the cardinality of Y is at least the number
of sequences in X. Split recursively on quantizations of each entry at each scale. -/
theorem seq_code [CompleteSpace Y] [Nonempty Y] :
    ∃ code : (ℕ → X) → Y, Function.Injective code := by
  choose child small sep using fun (n : ℕ) =>
    split h _ _ (pos n.unpair.2) (pos (n+1))
  let C (x : ℕ → X) (n : ℕ) : Cell Y :=
    Nat.rec ⟨Classical.ofNonempty,_,pos 0⟩
      (fun k c => child k c (x k.unpair.1)) n
  choose code enc using fun x => limit_cell (C x)
    (by rintro (_|n); exact le_rfl; exact (small n ..).1)
    (fun n => (small n ..).2)
  refine ⟨code, fun x y he => ?_⟩
  have step (n : ℕ) (e : C x n = C y n) :
      C x (n+1) = C y (n+1) ∧
      dist (x n.unpair.1) (y n.unpair.1) ≤ 2 * δ n.unpair.2 := by
    have i : code x ∈ (child n (C x n) (x n.unpair.1)).set := enc x (n+1)
    change child n (C x n) _ = child n (C y n) _ ∧ _
    rw [e]; rw [e, he] at i
    exact sep n _ _ _ _ i (enc y (n+1))
  have e (n) : C x n = C y n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n ih).1
  funext i
  apply dist_le_zero.mp
  apply ge_of_tendsto' lim
  intro j
  simpa using (step (Nat.pair i j) (e _)).2
