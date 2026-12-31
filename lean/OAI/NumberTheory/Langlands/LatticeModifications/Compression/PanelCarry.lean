module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Panel.PanelHeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Wrapped
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WarpTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Cut

/-!
# Carry estimate and finite patch comparison

Predict the carry in n+κ (noise n, hot κ) by replacing n with a tile start
in this addition. The residual carry is a wrapped change of small entropy.
The predicted carry is cheap too: after splitting off tile address in
the noise thermal, it's controlled by hot letters.

Use square widths (tiles as wide as the number of tiles).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Canvas Lab

variable {ι B : Type}

namespace Box

def Squares (b : Box ι) (ε : ℝ) : Prop :=
  ∀ i, ∃ k : ℕ+, (b i).bins = k * k ∧ 1 ≤ ε * k.val

variable [Fintype ι] {ε : ℝ} {b : Box ι} {M : Lab finiteKit} {σ : V ι}

lemma Squares.cut (h : b.Squares ε) (hp : 0 ≤ ε) {u : Option (Smooth ι M)}
    (hu : b.Supports u) (hs : Vpos σ) :
    ∃ (c : Box ι) (l : Levels c b) (s : l.tile → b.Noise), l.IsFine ε ∧ c.Supports u ∧
      ∀ n i, |b.point σ n i - b.point σ (s (l.t n)) i| ≤ ε * b.side σ i := by
  choose k hk hle using h
  let c : Box ι := fun i => {b i with bins := k i}
  let p : c.Cut b := fun i => ⟨k i, 1, hk i, (mul_one _).symm⟩
  refine ⟨c, p.levels, fun t => p.join (0, t, 0),
    p.fine hp (fun i => .inr (hle i)) (fun _ => .inl rfl),
    hu, ?_⟩
  rintro n i
  obtain ⟨⟨a, t, o⟩, rfl⟩ := p.join.surjective n
  obtain rfl : o = 0 := funext fun i => (p i).offset_zero rfl _
  unfold Levels.t point side
  rw [p.levels_apply]
  change |(b i).point (σ i) _ - (b i).point (σ i) (p.join (0, t, 0) i)| ≤ _
  rw [p.join_apply, p.join_apply, (p i).point_join, (p i).point_join,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, Pi.zero_apply, Cell.point_zero, sub_zero,
    (p i).side, ←mul_assoc]
  have hx := (c i).point_Ico (hs i) (a i)
  exact (abs_of_nonneg hx.1).le.trans (hx.2.le.trans
    (le_mul_of_one_le_left ((c i).side_pos (hs i)).le (hle i)))
end Box

variable [Fintype ι] [AddCommGroup B]
  {M : Lab finiteKit} {D : ALab finiteKit}
  {H : Geo finiteKit} {T w ε : ℝ} {x : State H D.lab}
  {m : Msg ι B M} {J : Mark ι B D} {σ : V ι}

namespace Panel

variable (p : Panel ι B M)

def hit (σ : V ι) (n κ : p.b.Noise) : G ι B :=
  p.b.node σ n + p.b.node σ κ - p.b.node σ (κ + n)

lemma hit_mem (σ : V ι) (n κ) : p.hit σ n κ ∈ p.b.outer σ B := by
  rw [hit, add_comm κ]
  exact (p.b.node_cong ..).symm.mem

abbrev Space := p.b.Noise × p.b.Noise × p.U

lemma hit_wrap (hs : Vpos σ) (s : p.b.Noise → p.b.Noise)
    (hle : ∀ n i, |p.b.point σ n i - p.b.point σ (s n) i| ≤ ε * p.b.side σ i) :
    Wrapped (p.b.side σ) (fun i : p.Space =>
      (p.hit σ i.2.1 i.1 - p.hit σ (s i.2.1) i.1).1) ε := by
  let e : p.Space ≃ p.Space :=
    ⟨fun i => (i.1 + (i.2.1 - s i.2.1), i.2), fun i => (i.1 - (i.2.1 - s i.2.1), i.2),
      fun _ => Prod.ext (add_sub_cancel_right ..) rfl, fun _ => Prod.ext (sub_add_cancel ..) rfl⟩
  refine ⟨p.b.side_pos hs, fun _ => mem_grid_iff.mp (sub_mem (p.hit_mem _ _ _) (p.hit_mem _ _ _)),
    fun i => p.b.point σ i.2.1 - p.b.point σ (s i.2.1),
    fun i => p.b.point σ (i.1 + s i.2.1), e,
    fun _ => p.b.point_inside hs _, ?_, fun _ => rfl, fun j =>
      FinLaw.expect_le _ (fun _ _ => hle _ j)⟩
  intro i
  dsimp only
  rw [show (e i).1 + s (e i).2.1 = i.1 + i.2.1 by dsimp [e];abel]
  simp only [hit, Prod.fst_sub, Prod.fst_add, Box.node]
  abel



omit [Fintype ι] in
private lemma framed {I : Type} {S P O K T F R : Canvas H I} {r d : ℝ}
    (h : Close d (P * (K * T)) (S * (K * T)))
    (ht : Close r T (F * R))
    (e : K * F * O = K * F * P) :
    Close (d + (r + r)) (S * K * T) (O * K * T) := by
  rw [←mul_assoc, ←mul_assoc] at h
  refine h.symm.trans ((ht.mul_left _).trans ?_)
  have he : O * K * (F * R) = P * K * (F * R) := by
    calc
      _ = K * F * O * R := by ac_rfl
      _ = _ := by rw [e];ac_rfl
  rw [←he]
  exact ht.symm.mul_left _

namespace Valid

variable {p} (h : p.Valid m J) [ReadingComparisonResults]
  (g : Good H w) (cap : Caps D x 0 T) (hp : 0 ≤ ε) (he : ε ≤ 1)
  (sq : p.b.Squares ε)
include h g cap hp he sq

lemma carry : p.CarryOK m.σ T (p.o.signal J T x)
    (1292 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w) := by
  let := g.control
  let := g.split
  obtain ⟨_, l, s, hf, supp, hle⟩ := sq.cut hp h.supports h.msg.pos
  have cap' := h.covers.caps_signal h.mark cap

  intro I c κ n u
  have co := l.state_tile g cap.le hp he hf supp h.supports
    (fun i => l.k (n i)) (fun i => l.t (n i)) (fun i => (l.e (n i)).2.2) u
  simp only [Levels.k, Levels.t, Prod.mk.eta, Gate.symm_apply_apply] at co
  let d i := c i + p.bump m.σ (s (l.t (n i))) (κ i)
  refine (framed (P:=tile d (p.o.signal J T x)) (d:=12 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w)
    ?_ co ?_).mono (le_of_eq (by ring))
  · rw [tile_mul]
    refine Wrapped.close_shift (B:=p.b.noise.lab.prod (p.b.noise.lab.prod p.U)) g
      (p.hit_wrap h.msg.pos _ hle) hp cap.le cap'
      (((lowAll_anchor _ _ _).mono cap.le).tens (p.b.low_state _ _ _ cap.le))
      (fun v => p.o.q (v, 0)) _ ?_
    intro i
    let t := s (l.t (n i))
    let old := p.hit m.σ t (κ i)
    let new := p.hit m.σ (n i) (κ i)
    change c i + p.o.q old + p.o.q ((new - old).1, 0) = c i + p.o.q new
    rw [show ((new - old).1, (0:B)) = new - old from
      Prod.ext rfl (by simp [new, old, hit, Box.node]),
      h.model.sub (p.hit_mem _ _ _) (p.hit_mem _ _ _)]
    abel
  · rw [←tile_anchor_pair]
    exact cap'.high.tile_shift _ ⟨fun i => p.bump m.σ (s i.2) i.1, trivial⟩ (fun _ => rfl)

lemma finite {a : Catalyst ι B} (ha : p.Blessed m J a) :
    let d := 1292 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w
    dist (extract T ((p.stage a).input m J T x)) (p.target J T x) ≤ d ∧
    |deficit T ((p.stage a).input m J T x)| ≤ d * √(rate H p.b.noise.lab) := by
  let := g.control
  let := g.split
  exact h.penalty ha cap (h.carry g cap hp he sq)

end Valid
end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
