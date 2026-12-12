module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ActionLaws
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Panels

A panel assigns colors (from a finite palette index type) to rows at
each place in a mode register. It comes with an averaging functional,
the limit of placewise averages.

When an operation, modeled here by a relation, respects supremum and
shift and charges volume at the rates of a panel, it prices calls and
squared distance at those same rates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

open Circuit Presentation ShiftedLattice Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A B M N : ThermalReg w} {J K : Type}

/-- An indexing of the rows of a register. The color type will
be finite. -/
structure Panel (M : ThermalReg w) (J : Type) where
  color : ∀ i, M i → J

namespace Panel

variable (p : Panel M J)

def comp (f : J → K) : Panel M K :=
  ⟨fun i k => f (p.color i k)⟩

def prod (q : Panel N K) : Panel (M ◇ N) (J × K) :=
  ⟨fun i k => (p.color i k.1, q.color i k.2)⟩

def reindex (e : ∀ i, M i ≃ N i) : Panel N J :=
  ⟨fun i k => p.color i ((e i).symm k)⟩

include p in
theorem nonempty : Nonempty J := by
  obtain ⟨i, _⟩ := (eventually_true (f := (w.U : Filter ι))).exists
  exact ⟨p.color i (Classical.arbitrary _)⟩

open MatrixIso

variable [Finite J]

def avg (f : J → ℝ) : ℝ :=
  limUnder w.U (fun i => 𝔼 k, f (p.color i k))

private theorem avg_spec (f : J → ℝ) :
    Tendsto (fun i => 𝔼 k, f (p.color i k)) w.U (𝓝 (p.avg f)) ∧
      Admissible w.U M.toFrame (fun i k => f (p.color i k) - p.avg f) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun j => f j ^ 2)
  obtain ⟨c, hc, ha⟩ := Admissible.recenter (X := M) (u := w.U)
    (s := fun i k => f (p.color i k))
    (.of_forall fun _ => Finset.expect_le Finset.univ_nonempty fun _ _ => hC _)
  rw [avg, hc.limUnder_eq]
  exact ⟨hc, ha⟩

theorem tendsto (f : J → ℝ) :
    Tendsto (fun i => 𝔼 k, f (p.color i k)) w.U (𝓝 (p.avg f)) :=
  (p.avg_spec f).1

theorem admissible (f : J → ℝ) :
    Admissible w.U M.toFrame (fun i k => f (p.color i k) - p.avg f) :=
  (p.avg_spec f).2

theorem avg_const (r : ℝ) : p.avg (fun _ => r) = r :=
  tendsto_nhds_unique (p.tendsto _) (by simp)

theorem avg_add (f g : J → ℝ) :
    p.avg (fun j => f j + g j) = p.avg f + p.avg g :=
  tendsto_nhds_unique (p.tendsto _) (by
    simpa only [Finset.expect_add_distrib] using (p.tendsto f).add (p.tendsto g))

theorem avg_mul (r : ℝ) (f : J → ℝ) :
    p.avg (fun j => r * f j) = r * p.avg f :=
  tendsto_nhds_unique (p.tendsto _) (by
    simpa only [← Finset.mul_expect] using (p.tendsto f).const_mul r)

private def lin : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun := p.avg
  map_add' := p.avg_add
  map_smul' := p.avg_mul

theorem avg_sub (f g : J → ℝ) :
    p.avg (fun j => f j - g j) = p.avg f - p.avg g :=
  map_sub p.lin f g

theorem avg_le {f : J → ℝ} {r : ℝ} (h : ∀ j, f j ≤ r) : p.avg f ≤ r :=
  le_of_tendsto' (p.tendsto f) fun _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => h _

open MeasureTheory

theorem integral_avg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → J → ℝ} (h : ∀ j, Integrable (f · j) μ) :
    (∫ t, p.avg (f t) ∂μ) = p.avg (fun j => ∫ t, f t j ∂μ) := by
  let := Fintype.ofFinite J
  rw [← funext (eval_integral h)]
  exact p.lin.toContinuousLinearMap.integral_comp_comm (.of_eval h)

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y]

/-- Input and output are related compatibly with sup, shift,
and volume at panel rates (up to a constant). -/
structure Meter (c : ℝ) (R : (J → X) → Y → Prop) : Prop where
  sup {x y z w} (hx : R x z) (hy : R y w) : R (x ⊔ y) (z ⊔ w)
  slide {x z} (hx : R x z) (t : ℝ) : R (fun j => shift (x j) t) (shift z t)
  cost {x z} (hx : R x z) : vol z = c + p.avg (fun j => vol (x j))

variable {p} {c : ℝ} {R : (J → X) → Y → Prop}
variable {x y : J → X} {z z' : Y}

theorem Meter.gap_eq (h : p.Meter c R) (hx : R x z) (hy : R y z') :
    gap z z' = p.avg (fun j => gap (x j) (y j)) := by
  unfold gap
  rw [h.cost (h.sup hx hy), h.cost hy, add_sub_add_left_eq_sub, ← p.avg_sub]
  rfl

theorem Meter.call_eq (h : p.Meter c R) (hx : R x z) (hy : R y z') (t : ℝ) :
    call z z' t = p.avg (fun j => call (x j) (y j) t) :=
  h.gap_eq hy (h.slide hx t)

variable [MetricSpace X] [Priced X] [MetricSpace Y] [Priced Y]

theorem Meter.dist_sq (h : p.Meter c R) (hx : R x z) (hy : R y z') :
    dist z z' ^ 2 = p.avg (fun j => dist (x j) (y j) ^ 2) := by
  simp only [Priced.dist_sq, h.call_eq hx hy, h.call_eq hy hx, ← p.avg_add]
  rw [integral_avg, p.avg_mul]
  exact fun j => (integrable_call_Ioi (x j) (y j) _).add (integrable_call_Ioi (y j) (x j) _)

theorem Meter.dist_le (h : p.Meter c R) (hx : R x z) (hy : R y z') {d : ℝ}
    (hd : ∀ j, dist (x j) (y j) ≤ d) :
    dist z z' ≤ d := by
  let := p.nonempty
  apply le_of_sq_le_sq _ (dist_nonneg.trans (hd (Classical.arbitrary _)))
  rw [h.dist_sq hx hy]
  exact p.avg_le fun j => pow_le_pow_left₀ dist_nonneg (hd j) _

theorem Meter.unique (h : p.Meter c R) (hx : R x z) (hy : R x z') : z = z' :=
  dist_le_zero.mp (h.dist_le hx hy fun _ => dist_le_zero.mpr rfl)

/-- Fill a closed relation if already able to reach over tuples in
bounded strips. -/
theorem Meter.fill [CompleteSpace Y] (h : p.Meter c R)
    (reach : ∀ (y : J → X) (t : ℝ), 0 ≤ t →
      (∀ j k, Strip (y j) (y k) t) → ∃ z, R y z)
    (close : ∀ {y : ℕ → J → X} {z : ℕ → Y} {z' : Y},
      (∀ j, Tendsto (y · j) atTop (𝓝 (x j))) →
      Tendsto z atTop (𝓝 z') → (∀ n, R (y n) (z n)) → R x z') :
    ∃ z, R x z := by
  let := p.nonempty
  let b := x (Classical.arbitrary _)
  let y (n : ℕ) (j : J) := clip (x j) b n
  choose z hz using fun n => reach (y n) (n + (n : ℝ)) (by positivity) fun _ _ =>
    (clip_strip _ _ (Nat.cast_nonneg n)).trans (clip_strip _ _ (Nat.cast_nonneg n)).symm
  have hy (j) : Tendsto (y · j) atTop (𝓝 (x j)) :=
    (tendsto_clip (x j) b).comp tendsto_natCast_atTop_atTop
  let := Fintype.ofFinite J
  have cz : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mpr hy).cauchySeq ε hε
    exact ⟨N, fun m hm n hn =>
      (h.dist_le (hz m) (hz n) (dist_le_pi_dist _ _)).trans_lt (hN m hm n hn)⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete cz
  exact ⟨w, close hy hw hz⟩

end Panel

/-! ## Asymptotic order -/

variable {Y : Type*} [Lattice Y] [Book Y]

/-- Inequality to within a gap that tends to zero. -/
def Below (x y : ℝ → Y) : Prop :=
  Tendsto (fun r => gap (x r) (y r)) atTop (𝓝 0)

namespace Below

variable {x y z x' y' : ℝ → Y}

theorem of_eventually (h : ∀ᶠ r in atTop, x r ≤ y r) : Below x y :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => (gap_eq_zero.mpr hi).symm)

theorem refl (x : ℝ → Y) : Below x x :=
  of_eventually (.of_forall fun _ => le_rfl)

private theorem of_sum (h : Below x y) (h' : Below x' y')
    {a b : ℝ → Y} (hsum : ∀ r, gap (a r) (b r) ≤ gap (x r) (y r) + gap (x' r) (y' r)) :
    Below a b :=
  squeeze_zero (fun _ => gap_nonneg ..) hsum (by simpa using Tendsto.add h h')

theorem trans (h : Below x y) (h' : Below y z) : Below x z :=
  h.of_sum h' fun _ => gap_triangle ..

theorem sup (h : Below x y) (h' : Below x' y') :
    Below (fun r => x r ⊔ x' r) (fun r => y r ⊔ y' r) :=
  h.of_sum h' fun _ => gap_sup_le ..

theorem inf (h : Below x y) (h' : Below x' y') :
    Below (fun r => x r ⊓ x' r) (fun r => y r ⊓ y' r) :=
  h.of_sum h' fun _ => gap_inf_le ..

theorem join (h : Below x z) (h' : Below y z) :
    Below (fun r => x r ⊔ y r) z := by
  simpa using h.sup h'

theorem meet (h : Below x y) (h' : Below x z) :
    Below x (fun r => y r ⊓ z r) := by
  simpa using h.inf h'

theorem slide (h : Below x y) (t : ℝ) :
    Below (fun r => shift (x r) t) (fun r => shift (y r) t) := by
  simpa only [Below, gap_shift] using h

theorem comp (h : Below x y) {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Below (fun r => x (f r)) (fun r => y (f r)) :=
  Tendsto.comp h hf

theorem negligible [Light Y] (a b : Y) :
    Below (fun r => shift a (-r)) (fun _ => b) := by
  unfold Below
  simp only [← call_eq_gap]
  exact squeeze_zero (fun _ => call_nonneg ..) (fun _ => call_le_tail ..) (tendsto_tail b a)

variable [MetricSpace Y] [Priced Y]

/-- Pass to a limit under uniform approximation of both sides. -/
theorem close {xₙ yₙ : ℕ → ℝ → Y} {a b : ℕ → ℝ} (h : ∀ n, Below (xₙ n) (yₙ n))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hx : ∀ n r, dist (x r) (xₙ n r) = a n)
    (hy : ∀ n r, dist (y r) (yₙ n r) = b n) : Below x y := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := ((ha.add hb).eventually
    (gt_mem_nhds (by simpa using half_pos hε : (0:ℝ) + 0 < ε / 2))).exists
  filter_upwards [Metric.tendsto_nhds.mp (h n) _ (half_pos hε)] with r hr
  apply (dist_triangle _ (gap (xₙ n r) (yₙ n r)) _).trans_lt
  rw [← add_halves ε]
  refine add_lt_add ((dist_gap_le ..).trans_lt ?_) hr
  rw [hx, hy]
  exact hn

variable {l u : Y}

private def test (l u a : Y) : ℝ := dist l a ^ 2 - dist u a ^ 2

private theorem test_le (hl : l ≤ u) (hu : u ≤ shift l 1) (a b : Y) :
    test l u a ≤ test l u b + 2 * gap a b := by
  apply (sq_sub_mono hl (le_sup_left (a := a) (b := b))).trans
  have h := sq_sub_le (le_sup_right (a := a) (b := b)) hu
  rw [dist_comm b, dist_comm _ u, dist_comm b, dist_comm _ l] at h
  unfold test gap
  linarith only [h]

/-- A squared-distance difference test determined by an asymptotic
order sandwich. -/
theorem test_eq (hl : l ≤ u) (hu : u ≤ shift l 1)
    {p : ℝ → Y} {a : Y} {d : ℝ}
    (hp : ∀ r, dist l (p r) ^ 2 - dist u (p r) ^ 2 = d)
    (h₁ : Below (fun r => p (-r)) (fun _ => a))
    (h₂ : Below (fun _ => a) p) :
    dist l a ^ 2 - dist u a ^ 2 = d := by
  change ∀ r, test l u (p r) = d at hp
  have ht {x y : ℝ → Y} (h : Below x y) (c : ℝ) :
      Tendsto (fun r => c + 2 * gap (x r) (y r)) atTop (𝓝 c) := by
    simpa using (Tendsto.const_mul 2 h).const_add c
  change test l u a = d
  refine le_antisymm (ge_of_tendsto' (ht h₂ _) fun r => ?_)
    (ge_of_tendsto' (ht h₁ _) fun r => ?_)
  · rw [← hp r]
    exact test_le hl hu ..
  · rw [← hp (-r)]
    exact test_le hl hu ..

end Below

/-! ## Compatibility with packing and gates -/

variable {X : ThermalReg w → Type u} [Wires X] [∀ A, Lattice (X A)]
variable [∀ A, Book (X A)] [LatticeAction X]
variable {x y : ℝ → X A}

open LatticeAction

theorem Below.pack_left (h : Below x y) (z : ℝ → X B) :
    Below (fun r => z r ⊠ x r) (fun r => z r ⊠ y r) := by
  simpa only [Below, gap_pack_left] using h

theorem Below.pack_right (h : Below x y) (z : ℝ → X B) :
    Below (fun r => x r ⊠ z r) (fun r => y r ⊠ z r) := by
  simpa only [Below, gap_pack_right] using h

theorem below_run (g : A ⇝ B) :
    Below (fun r => run g (x r)) (fun r => run g (y r)) ↔ Below x y := by
  simp only [Below, gap_run]

theorem Below.run_gate (h : Below x y) (g : A ⇝ B) :
    Below (fun r => run g (x r)) (fun r => run g (y r)) :=
  (below_run g).mpr h

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws
