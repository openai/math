module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof.PeelGeometry
import OAI.NumberTheory.Langlands.TensorStrip

/-!
# Squaring probes

A probe has high response after old (simulated) projection in every
world in the region. Cost is low response after true projection in
the fixed bench, per unit projection rank. Two ways to square a probe:
responses polarize, average cost doesn't increase.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof

open scoped Ac Tensor Topology
open Filter

variable {C D : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
  {i : TFun C D} {I : C → Type} {o : Ops I} {t : Truth i o}
  {F : Filter (Sim I)}
  {X Y : C}

def combine (o : Ops I) : Bool → I X → I Y → I (X ⊗ₒ Y)
  | false => o.both
  | true => either o

def chance : Bool → ℝ → ℝ
  | false, p => p*p
  | true, p => p+p-p*p

lemma chance_bounds (b : Bool) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    0 ≤ chance b p ∧ chance b p ≤ 1 := by
  cases b <;> simp only [chance] <;> constructor <;> nlinarith [sq_nonneg (1-p)]

omit [TensorMeasured C] in
lemma combine_success {s : Size I} (hs : Possible o s) {x : I X} {g : Mor X Y} (hg : g.Epic)
    {p : ℝ} (lo : 0 ≤ p) (h : p * len C Y ≤ s (o.push g x)) (b : Bool) :
    chance b p * (len C Y * len C Y) ≤ s (o.push (g ⊗ₐ g) (combine o b x x)) := by
  obtain ⟨D, _, _, _, _, i, t, c, e⟩ := hs
  dsimp only at e
  rw [e, Truth.size, t.push] at h
  rw [e, Truth.size, t.push]
  let U := (i.map g).push (t.cut x)
  change p * len C Y ≤ rk U at h
  cases b with
  | false =>
    rw [chance, combine, t.both, ← Mor.seq_push, ← i.mul_nat, Mor.seq_push, hom_rank,
      Sb.push_tensor, Sb.rk_tensor, mul_mul_mul_comm p]
    exact mul_self_le_mul_self (mul_nonneg lo ((len C).nonneg Y)) h
  | true =>
    have pair : (i.map g ⊗ₐ i.map g).push ((t.cut x).boxPlus (t.cut x)) = U.boxPlus U := by
      rw [Sb.boxPlus, Mor.push_sup, ← Sb.tensor_top, ← Sb.top_tensor, Sb.push_tensor,
        Sb.push_tensor, Mor.push_top, (c.exact.map_epic hg).range, Sb.tensor_top, Sb.top_tensor]
      rfl
    rw [chance, combine, either_cut, ← Mor.seq_push, ← i.mul_nat, Mor.seq_push, hom_rank,
      pair, Sb.rk_boxPlus, c.size]
    have u : rk U ≤ len C Y := by
      rw [← c.size, ← Sb.rk_top]
      exact rk_mono le_top
    have := mul_self_le_mul_self (sub_nonneg.mpr u) (sub_le_sub_left h (len C Y))
    linarith only [this]

lemma box_ker {g : Mor X Y} (hg : g.Epic) :
    (g ⊗ₐ g).ker = g.ker.boxPlus g.ker := by
  rw [Mor.ker_tensor_epic hg hg, Sb.tensor_top, Sb.top_tensor, Sb.boxPlus]

variable {region : Set (Size I)} {x k : I X} {V : D} {q : Mor (i X) V} {p : ℝ}

structure Probe (t : Truth i o) (F : Filter (Sim I)) (region : Set (Size I))
    (x k : I X) (q : Mor (i X) V) (p : ℝ) : Prop where
  epi : q.Epic
  ker : q.ker = t.cut k
  pos : 0 < len D V
  lo : 0 ≤ p
  hi : p ≤ 1
  success : ∀ᶠ σ in F, ∃ (Y : C) (g : Mor X Y), g.Epic ∧ g.ker = σ k ∧ len C Y = len D V ∧
    ∀ s ∈ region, p * len C Y ≤ s (o.push g x)

omit [TensorMeasured C] [TensorMeasured D] in
lemma Probe.start (m : Mimic t F) (hp : Seen t region x p) (lo : 0 ≤ p) (hi : p ≤ 1)
    (pos : 0 < len D (t.cut x).quot) :
    Probe t F region x x (t.cut x).proj p := by
  refine ⟨(t.cut x).proj_epic, (t.cut x).ker_proj, pos, lo, hi, ?_⟩
  filter_upwards [m.size x] with σ h
  change rk (σ x) = rk (t.cut x) at h
  refine ⟨_, _, (σ x).proj_epic, (σ x).ker_proj, ?_, hp _ h⟩
  rw [quotient_len, quotient_len, m.comp.size, h]

lemma Probe.step (m : Mimic t F) (worlds : ∀ s ∈ region, Possible o s)
    (r : Probe t F region x k q p) (b : Bool) :
    Probe t F region (combine o b x x) (either o k k) (square q) (chance b p) := by
  obtain ⟨lo, hi⟩ := chance_bounds b r.lo r.hi
  refine ⟨(i.mul X X).inv_epic.seq (r.epi.tensor r.epi), ?_, ?_, lo, hi, ?_⟩
  · rw [square, Mor.ker_seq, ← IsoA.push_eq_pull, box_ker r.epi, r.ker, either_cut]
  · rw [len_tObj]; exact mul_pos r.pos r.pos
  · filter_upwards [r.success, m.either_eq k k] with σ h e
    obtain ⟨Y, g, epi, ker, size, one⟩ := h
    refine ⟨_, _, epi.tensor epi, ?_, ?_, ?_⟩
    · rw [box_ker epi, ker, e]
    · rw [len_tObj, size, len_tObj]
    · intro s hs
      rw [len_tObj]
      exact combine_success (worlds s hs) epi r.lo (one s hs) b

/-- Meeting the success request can be combined with peeling against
an entire countable delivery sequence. -/
lemma Probe.apply [F.NeBot] [CountableInterFilter F] (m : Mimic t F)
    (r : Probe t F region x k q p) (B : ℕ → Home o) (j : Bench i o)
    (f : ∀ n, Mor (i (B n).H) j.H) (y : I Y) :
    ∃ (Z : C) (z : I Z), len C Z = len D V ∧
      (∀ s ∈ region, p * len C Z ≤ s z) ∧
      (∀ n, delivered (B n) j (f n) (o.both y x) ≤ j.cut (o.both y x) →
        rk ((B n).cut (o.both y z)) ≤
          rk ((B n).cut y) * len D V -
            (rk (delivered (B n) j (f n) y) * len D V - loss j q x * len C Y)) := by
  have h := eventually_countable_forall.mpr fun n => m.projects_pair r.ker (B n) y x
  obtain ⟨_, ⟨Z, g, _, ker, size, s⟩, projects⟩ := (r.success.and h).exists
  exact ⟨_, _, size, s, fun n d =>
    (projects n g ker).trans (delivered_drop m.comp r.epi _ _ _ _ _ d)⟩

/-- Arbitrarily high success probes cannot all be cheap: this would let
us repeatedly reduce the budget of successful names. -/
lemma exhaust [F.NeBot] [CountableInterFilter F] (m : Mimic t F)
    {j : Bench i o} (d : Delivered j) (fill : Fills j region)
    (pos : 0 < len D j.H)
    (supply : ∀ δ : ℝ, 0 < δ → ∃ (X : C) (x k : I X) (V : D) (q : Mor (i X) V) (p : ℝ),
      Probe t F region x k q p ∧ 1 - δ ≤ p ∧ loss j q x ≤ len D j.H/4 * len D V) :
    False := by
  obtain ⟨B, f, M, bound, delivers⟩ := d
  -- Any sufficiently large name has budget left for at least u peels.
  have lower (u : ℕ) {Y} (y : I Y) (large : len D j.H/2 * len C Y < rk (j.cut y)) :
      ∀ᶠ n in atTop, u * (len D j.H/4) * len C Y ≤ rk ((B n).cut y) := by
    induction u generalizing Y with
    | zero =>
      apply Eventually.of_forall
      intro n
      rw [Nat.cast_zero, zero_mul, zero_mul]
      exact (len C).sb_nonneg _
    | succ u ih =>
      -- Find z nearly full so that (y,z) is large.
      obtain ⟨a, a₀, a₁⟩ := exists_between large
      obtain ⟨δ, hδ, fill⟩ := fill y _ (sub_pos.mpr a₁)
      obtain ⟨X, x, k, V, q, p, r, high, cheap⟩ := supply δ hδ
      obtain ⟨Z, z, size, heat, peel⟩ := r.apply m B j f y
      have Zpos : 0 < len C Z := size.symm ▸ r.pos
      have large' : len D j.H/2 * len C (Y ⊗ₒ Z) < rk (j.cut (o.both y z)) := by
        rw [len_tObj, ← mul_assoc]
        have h := fill z (fun s hs => (mul_le_mul_of_nonneg_right high Zpos.le).trans (heat s hs))
        rw [sub_sub_cancel] at h
        exact (mul_lt_mul_of_pos_right a₀ Zpos).trans_le h
      -- Recover additional cost via delivery gap.
      filter_upwards [ih _ large', (delivers (o.both y x)).1,
        (delivers y).2.eventually (lt_mem_nhds large)] with n old le gt
      change _ < rk (delivered _ _ _ _) at gt
      rw [len_tObj, size] at old
      rw [Nat.cast_succ]
      apply le_of_mul_le_mul_right _ r.pos
      linarith only [old, peel n le, mul_le_mul_of_nonneg_right cheap ((len C).nonneg Y),
        mul_le_mul_of_nonneg_right gt.le r.pos.le]
  -- Impossible for large u starting at the unit.
  let e : I (tUnit C) := o.old ⊤
  have start : len D j.H/2 * len C (tUnit C) < rk (j.cut e) := by
    unfold e
    rw [j.old, AF.sub_top, Sb.rk_tLeft_sub, Sb.rk_top, m.comp.size, len_tUnit]
    linarith only [pos]
  obtain ⟨u, hu⟩ := exists_nat_gt (M / (len D j.H/4))
  obtain ⟨n, low, hi⟩ := ((lower u e start).and bound).exists
  apply not_le_of_gt ((div_lt_iff₀ (by positivity)).mp hu)
  unfold e at low
  rw [(B n).old, AF.sub_top, Sb.rk_tLeft_sub, Sb.rk_top] at low
  exact le_trans (by simpa [len_tUnit] using low) hi

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof
