module

public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Opening
public import OAI.NumberTheory.Transcendence.Schanuel.Signs.Crossing
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.DigitGrading
public import OAI.NumberTheory.Transcendence.Schanuel.Register.GradeLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Register.BasisChange
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.MatrixAction

/-!
# Signed diamonds

A corner of opposite-signed intervals closes up (top = join), and
resolution is propagated across the corner. This combines the G7
barrier with exact arithmetic of dyadic widening.

Also sign propagation through taking meets.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register MovingFlags Growth LimitState Filter
open scoped Alphabet

variable {ι : Type}
variable [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι}

local notation "Ω" => UltraGerm M.U ℂ
local notation "sl" z => (z • (1 : Matrix Unit Unit Ω))

variable {z w : UltraGerm M.U ℂ}

section

variable {n : ι → ℕ} {x y a b : Register M.toScaledFamily n Unit}

theorem length_graph (hx : Band 0 1 x) (hy : Band 0 1 y) (hz : M.K.log.Sub z) :
    length (graph x y z) = length x + length y :=
  (length_push (gl_rise hz) (band_pair.mpr ⟨hx,hy⟩).lower).trans (length_pair ..)

theorem graph_pull (hx : Band 0 1 x) (hy : Band 0 1 y) (hz : M.K.log.Sub z) :
    graph x y z = pull (rise (-z)) (pair x y) :=
  push_eq_pull (gl_rise hz) (band_pair.mpr ⟨hx,hy⟩)

theorem graph_self (hx : Band 0 1 x) (mx : Maxwell M x) (hz : M.K.log.Sub z) :
    graph x x z = pair x x :=
  eq_of_length_le (graph_le le_rfl le_rfl hx hx (mx z hz))
    (by rw [length_graph hx hx hz, length_pair])

theorem graph_between (hx : Band 0 1 x) (hy : Band 0 1 y)
    (mx : Maxwell M x) (my : Maxwell M y)
    (hxy : x ≤ y) (hz : M.K.log.Sub z) :
    graph x y z ∈ Set.Icc (pair x x) (pair y y) := by
  rw [← graph_self hx mx hz, ← graph_self hy my hz]
  exact ⟨graph_mono le_rfl hxy _, graph_mono hxy le_rfl _⟩

/-- Fixed point graph for slopes not witnessed. -/
theorem graph_constant (hx : Band 0 1 x) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) (h : Arrow (sl z) y x) : graph x y z = pair x y :=
  eq_of_length_le (graph_le le_rfl le_rfl hx hy h) (by rw [length_graph hx hy hz, length_pair])

theorem graph_inf (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (hb : Band 0 1 b) (hz : M.K.log.Sub z) :
    graph (x ⊓ a) (y ⊓ b) z = graph x y z ⊓ graph a b z := by
  rw [graph_pull (hx.inf ha) (hy.inf hb) hz,
    graph_pull hx hy hz, graph_pull ha hb hz, pair_inf]
  exact forward_inf (M.quasi_q ..) _ _ _

theorem clouded_graph (hx : Band 0 1 x) (hy : Band 0 1 y)
    (f : ι → ℂ → ℂ) (hf : ∀ i, ContinuousOn (f i) (Metric.closedBall 0 1)) :
    HasContinuousRep (fun z : ι → ClosedUnitDisc => graph x y (seqGerm M.U fun i => f i (z i))) := by
  simp_rw [graph, ← flicker_rise]
  exact (HasContinuousRep.const (band_pair.mpr ⟨hx,hy⟩)).push_vary
    (g := fun i (z : ClosedUnitDisc) => rise (f i z)) (.of_forall fun i => continuous_rise.comp (hf i).domRestrict)

theorem Pos.self (hx : Band 0 1 x) (mx : Maxwell M x) : Pos x x := by
  intro f _ hf
  simp_rw [fun z => graph_self hx mx (small_slope M hf z)]
  exact .const (band_pair.mpr ⟨hx,hx⟩)

theorem Pos.inf (px : Pos x y) (pa : Pos a b) (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (hb : Band 0 1 b) :
    Pos (x ⊓ a) (y ⊓ b) := by
  intro f hd hf
  refine SuperDisc.disc ?_ (fun z =>
    length_graph (hx.inf ha) (hy.inf hb) (small_slope M hf z))
  simp_rw [fun z => graph_inf hx hy ha hb (small_slope M hf z)]
  exact (px f hd hf).superDisc.inf (pa f hd hf).superDisc

theorem Pos.swap (px : Pos x a) (hx : Band 0 1 x) (ha : Band 0 1 a)
    (hy : Band 0 1 y) (my : Maxwell M y) (le : y ≤ a) : Pos (x ⊓ y) y := by
  simpa only [inf_eq_right.mpr le] using px.inf (.self hy my) hx ha hy hy

theorem Pos.conj (h : Pos x y) : Minus (Register.conj x) (Register.conj y) := by
  intro f hd hf
  change Disc (fun z => graph _ _ (germConj M.U (seqGerm M.U fun i => f i (z i))))
  simp_rw [← graph_conj]
  exact (h f hd hf).relabel (.addEquiv _)

theorem Minus.conj (h : Minus x y) : Pos (Register.conj x) (Register.conj y) := by
  intro f hd hf
  suffices d : Disc (fun z => Register.conj (graph x y (germConj M.U (seqGerm M.U fun i => f i (z i))))) by
    simpa [graph_conj] using d
  exact (h f hd hf).relabel (.addEquiv _)

/-! ## The two crossings -/

private theorem center (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (lx : x ≤ a) (ly : y ≤ a) :
    D (pair x a) (graph y a 1) = D a y := by
  have push1 : push (sl (1 : Ω)) a = a := by rw [one_smul, push_one ha.lower]
  rw [D_via_sup, opening hx hy ha M.K.log.sub_one, push1,
    sup_eq_right.mpr (sup_le lx ly), length_pair,
    length_graph hy ha M.K.log.sub_one, D_of_le ly]
  ring

variable {m p : ι → ℕ}

private theorem widen (hx : Band 0 1 x) (hy : Band 0 1 y)
    (e : p ≤ m) (h : m ≤ n)
    (f : ι → ℂ) (hf : M.K.log.Sub (seqGerm M.U f))
    (hb : ∀ᶠ i in M.U, Binary (m i - p i) (f i)) :
    lowBits p (graph x y (seqGerm M.U f)) =
      lowBits p (graph (lowBits m x) (lowBits m y) (seqGerm M.U f)) := by
  have hz : matrixGerm M.U (fun i => rise (-f i)) = rise (-seqGerm M.U f) :=
    flicker_rise M.U _
  rw [graph_pull hx hy hf, graph_pull (hx.lowBits h) (hy.lowBits h) hf, ← hz, ← lowBits_pair h]
  exact lowBits_pull_of_binary e h (hb.mono fun _ hi => hi.neg.rise_entries)
    (M.quasi_q ..) (M.quasi_q ..) _

private theorem matched (hx : Band 0 1 x) (hy : Band 0 1 y) (ha : Band 0 1 a)
    (e : p ≤ m) (h : m ≤ n)
    (f : ι → ℂ) (hf : M.K.log.Sub (seqGerm M.U f))
    (hb : ∀ᶠ i in M.U, Binary (m i - p i) (f i)) :
    D (lowBits p (graph x a (seqGerm M.U f))) (lowBits p (graph y a (seqGerm M.U f))) ≤
      D (lowBits m x) (lowBits m y) := by
  rw [widen hx ha e h f hf hb, widen hy ha e h f hf hb]
  exact (D_lowBits e ..).trans ((D_push ..).trans (by rw [D_pair, D_self, add_zero]))

private theorem center_low (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (lx : x ≤ a) (ly : y ≤ a) (e : p ≤ n) :
    D (lowBits p (graph x a 0)) (lowBits p (graph y a 1)) =
      D (lowBits p a) (lowBits p y) := by
  have hy' : lowBits p (graph y a 1) = graph (lowBits p y) (lowBits p a) 1 :=
    (widen hy ha le_rfl e (fun _ => 1) M.K.log.sub_one
      (.of_forall fun _ => Binary.one _)).trans (lowBits_self _)
  rw [graph_zero hx ha, lowBits_pair e, hy']
  exact center (hx.lowBits e) (hy.lowBits e) (ha.lowBits e)
    (lowBits_mono e lx) (lowBits_mono e ly)

private theorem discContraction (hx : Band 0 1 x) (ha : Band 0 1 a)
    (mx : Maxwell M x) (ma : Maxwell M a) (lx : x ≤ a)
    (e : p ≤ n) (h : D (lowBits p a) (lowBits p x) = D a x)
    {f : (ι → ClosedUnitDisc) → Ω} (hf : Disc (fun w => graph x a (f w)))
    (hf' : ∀ w, M.K.log.Sub (f w)) :
    Disc (fun w => lowBits p (graph x a (f w))) := by
  rw [D_of_le lx, D_of_le (lowBits_mono e lx)] at h
  refine (discContraction_lowBits e).disc ?_ hf (fun w => graph_between hx ha mx ma lx (hf' w))
  rw [lowBits_pair e, lowBits_pair e, length_pair, length_pair, length_pair, length_pair]
  linear_combination 2 * h

end

variable {x y a : FullRegister M Unit}

theorem graph_tiny (hx : FullRegister.Tight x) (hy : FullRegister.Tight y)
    (hz : M.K.log.Sub z) (hw : M.K.log.Sub w) (ht : M.K.Tiny (z-w)) :
    graph x y z = graph x y w := by
  have g := graph_constant hx.band hy.band (hz.sub hw) (FullRegister.arrow_tiny hy hx (by rintro ⟨⟩ ⟨⟩; simpa using ht))
  have eq : rise z = rise w * rise (z-w) := by rw [rise_mul, add_sub_cancel]
  rw [graph, eq, push_mul (small_rise hw) (small_rise (hz.sub hw)), ← graph, g, graph]

omit [DigitScale.Facts] in
theorem Resolved.conj {α : Type} [Finite α] {x y : FullRegister M α} (h : Resolved x y) :
    Resolved (Register.conj x) (Register.conj y) :=
  h.imp fun c hc => by rwa [lowBits_conj (cut_le M _), lowBits_conj (cut_le M _), D_conj, D_conj]

/-- Corner closure for tight intervals of opposite signs. -/
theorem corner
    (tx : FullRegister.Tight x) (ty : FullRegister.Tight y) (ta : FullRegister.Tight a)
    (mx : Maxwell M x) (my : Maxwell M y) (ma : Maxwell M a)
    (lx : x ≤ a) (ly : y ≤ a)
    (px : Pos x a) (ny : Minus y a)
    (rx : Resolved x a) (ry : Resolved y a)
    (fin : ∃ C : ℝ, D a y ≤ algebraMap ℝ _ C) :
    x ⊔ y = a ∧ Resolved (x ⊓ y) a := by
  have hx := tx.band
  have hy := ty.band
  have ha := ta.band
  obtain ⟨c, hc, ex, ey⟩ := ((eventually_ge_atTop 0).and (rx.eventually.and ry.eventually)).exists
  apply diamond_of_crossing lx ly rx (c := c+6)
  have e := cut_le M c
  rw [← ey, ← center_low hx hy ha lx ly e]
  refine crossing hc (fun z => lowBits _ (graph x a z)) (fun z => lowBits _ (graph y a z))
    (fun f hd hf => discContraction hx ha mx ma lx e ex (px f hd hf) (small_slope M hf))
    (fun f hd hf => discContraction hy ha my ma ly e ey (ny f hd hf) (small_star_slope M hf))
    (fun _ _ hz hw ht => congrArg _ (graph_tiny tx ta hz hw ht))
    (fun _ _ hz hw ht => congrArg _ (graph_tiny ty ta hz hw ht)) ?_
    (matched hx hy ha (cut_mono M (by linarith)) (cut_le M _))
  refine fin.imp fun _ h z w hz hw => (D_lowBits e ..).trans ?_
  have e₁ := (graph_between hx ha mx ma lx hz).2
  have e₂ := (graph_between hy ha my ma ly hw).2
  refine (D_mono_left e₁ _).trans (le_trans ?_ h)
  rw [D_of_le e₂, length_pair, length_graph hy ha hw, D_of_le ly, add_sub_add_right_eq_sub]

end OAI.NumberTheory.Transcendence.Schanuel.Signs
