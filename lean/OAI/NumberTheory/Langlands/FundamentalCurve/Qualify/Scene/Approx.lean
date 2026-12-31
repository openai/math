module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Seen
public import OAI.SetTheory.Langlands.SmallIndex

/-!
# Approximation exactness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open SetTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


theorem exactify {ι : Type} {F : Filter ι} [CardinalInterFilter F (Order.succ Cardinal.continuum)]
    (f : ι → ℝ) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, f i ≤ ε) :
    ∀ᶠ i in F, f i ≤ 0 := by
  have all : ∀ᶠ i in F, ∀ ε : {x : ℝ // 0 < x}, f i ≤ ε :=
    (SmallIndex.real.subtype _).eventually fun ε => h ε ε.2
  exact all.mono fun _ hi => le_of_forall_pos_le_add fun ε he =>
    (hi ⟨ε, he⟩).trans_eq (zero_add _).symm

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable {s : Scene t C v} {Z : Gate L} {A : R.N}
variable {e d : Expr D A}
variable {x y : s.ι → (out t C Z A).Cut}

theorem Seen.dist_eq (h : s.Seen Z e x) (k : s.Seen Z d y) :
    ∀ᶠ i in s.F, dist (x i) (y i) = s.δ Z e d := by
  suffices ∀ᶠ i in s.F, |dist (x i) (y i) - s.δ Z e d| ≤ 0 from
    this.mono fun _ hi => sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  refine exactify _ fun ε he => ?_
  have hp : 0 < ε/4 := by positivity
  obtain ⟨a, ea, xa⟩ := h _ hp
  obtain ⟨b, db, yb⟩ := k _ hp
  filter_upwards [xa, yb, s.seed_dist Z a b] with i ix iy ii
  refine (abs_sub_le _ (dist (s.draw Z a i) (s.draw Z b i)) _).trans ?_
  rw [← add_halves ε]
  apply add_le_add
  · exact (dist_dist_dist_le ..).trans (by linarith)
  · rw [ii, abs_sub_comm]
    exact (s.δ_change ..).trans (by linarith)

theorem Seen.eq (h : s.Seen Z e x) (k : s.Seen Z d y) (a : s.δ Z e d = 0) :
    ∀ᶠ i in s.F, x i = y i :=
  (h.dist_eq k).mono fun _ hi => dist_eq_zero.mp (hi.trans a)

theorem close (e : Expr D A) (x : s.ι → (out t C Z A).Cut)
    (lim : ∀ ε : ℝ, 0 < ε → ∃ d y, s.Seen Z d y ∧ s.δ Z e d < ε ∧
      ∀ᶠ i in s.F, dist (x i) (y i) < ε) : s.Seen Z e x := by
  intro ε he
  obtain ⟨d, y, h, k, b⟩ := lim _ (half_pos he)
  obtain ⟨a, v, w⟩ := h _ (half_pos he)
  refine ⟨a, (s.δ_triangle Z e d _).trans_lt (by linarith), ?_⟩
  filter_upwards [b, w] with i b w
  exact (dist_triangle _ (y i) _).trans_lt (by linarith)

theorem Seen.congr (h : s.Seen Z e x) (a : s.δ Z d e = 0) (b : ∀ᶠ i in s.F, y i = x i) :
    s.Seen Z d y :=
  close _ _ fun ε he => ⟨_, _, h, a ▸ he, b.mono fun i hi => by rwa [hi, dist_self]⟩


theorem Seen.sup (h : s.Seen Z e x) (k : s.Seen Z d y) :
    s.Seen Z (e ⊔ d) (fun i => x i ⊔ y i) := by
  intro ε he
  obtain ⟨a, ea, xa⟩ := h _ (half_pos he)
  obtain ⟨b, db, yb⟩ := k _ (half_pos he)
  refine ⟨a ⊔ b, (s.δ_sup Z e d (ext a) (ext b)).trans_lt (by linarith), ?_⟩
  filter_upwards [xa, yb] with i ix iy
  exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_right (rdist_nonneg ..))
    (rdist_sup_add_rdist_inf (x i) (y i) (s.draw Z a i) (s.draw Z b i)))
    ((add_lt_add ix iy).trans_eq (add_halves _))

theorem Seen.inf (h : s.Seen Z e x) (k : s.Seen Z d y) :
    s.Seen Z (e ⊓ d) (fun i => x i ⊓ y i) := by
  intro ε he
  obtain ⟨a, ea, xa⟩ := h _ (half_pos he)
  obtain ⟨b, db, yb⟩ := k _ (half_pos he)
  refine ⟨a ⊓ b, (s.δ_inf Z e d (ext a) (ext b)).trans_lt (by linarith), ?_⟩
  filter_upwards [xa, yb] with i ix iy
  exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_left (rdist_nonneg ..))
    (rdist_sup_add_rdist_inf (x i) (y i) (s.draw Z a i) (s.draw Z b i)))
    ((add_lt_add ix iy).trans_eq (add_halves _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
