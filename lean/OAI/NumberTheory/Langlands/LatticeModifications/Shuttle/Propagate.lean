module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Bell
public import OAI.NumberTheory.Langlands.Probe.Gauge
import OAI.NumberTheory.Langlands.Probe.Funded.ShuttleRecover
import OAI.NumberTheory.Langlands.Price.RCheap
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.RCost

/-!
# Sweeping propagation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

open Probe Filter Topology

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
  {T D : DGCat.{0}} [Stable T] [Stable D] {m : ℤ}
variable (r : Run ι m)
  (P : Price D.triCat) (Q : Price T.triCat)
  (V : Price (cat ℚ d T).triCat)
  (F : D.triCat ⥤ (cat ℚ d T).triCat)

structure Sound : Prop where
  display : P.Display V F
  integral : Q.IsIntegral
  exact (x) : TriCat.Exact (C := (cat ℚ d T).triCat) (D := T.triCat) (Probe.eval ℚ d T x)
  bound {x} : r.floor ≤ x → x ≤ r.ceiling → ∀ X, Q.mass ((Probe.eval ℚ d T x).obj X) ≤ r.cap * V.mass X
  pay {x} : r.floor ≤ x → x ≤ r.ceiling →
    ∀ {X}, V.High r.p X → Q.High (-m-1) ((Probe.eval ℚ d T x).obj X)
  fund : ∃ B z, Funded (C := (cat ℚ d T).triCat) (A := T.triCat) d B (Probe.eval ℚ d T) Q V z

variable {Y K : Diag seq D}

/-- The verification points. All errors except reset bounds pertain
only to attachment steps. -/
structure Loop (t : Track P r.θ Y) (f : K ⟶ Y) where
  κ (s : ℕ) : F.obj (K.ob s) ⟶ F.obj (t.A.ob s)
  factor (s) : F.map (atV f s) = κ s ≫ F.map (atV t.map s)
  step (s) : F.map (K.step s) ≫ κ (s+1) = κ s ≫ F.map (t.A.step s)
  high (s : ℕ) {x} : r.center s ≤ x → x ≤ r.ceiling →
    Q.High (-m-1) ((Probe.eval ℚ d T x).obj (F.obj (K.ob s)))
  fee (s : ℕ) : r.degree (s+1) ≤ m →
    Q.rcost (bell (r.degree (s+1))) ((Probe.eval ℚ d T (r.center (s+1))).map (κ (s+1))) ≤ r.err s
  delta (s : ℕ) : r.degree (s+1) ≤ m →
    ∀ {x}, r.center (s+1) ≤ x → x ≤ r.ceiling →
    Q.High (-(r.degree (s+1))-1)
      (T.triCat.coneObj ((Probe.eval ℚ d T x).map (F.map (K.step s))))

namespace Loop
variable {r P Q V F} {t : Track P r.θ Y} {f : K ⟶ Y}
variable (h : Sound r P Q V F) (tax : r.Tax d P Y) (c : Loop r P Q F t f)

private def defect (s : ℕ) := (cat ℚ d T).triCat.coneObj (c.κ s)

include h

private lemma defect_high (s : ℕ) {x} (xl : r.center s ≤ x) (xu : x ≤ r.ceiling) :
    Q.High (-m-1) ((Probe.eval ℚ d T x).obj (c.defect s)) :=
  Q.high_right (((cat ℚ d T).triCat.coneObj_ext (c.κ s)).map (h.exact x))
    (h.pay (fun i => ((r.floor_lt s i).le.trans (xl i))) xu
      (h.display.high (P.high_mono (t.leg s).high (r.p_lt s).le)))
    (c.high s xl xu) (by linarith)

private def Ok (s : ℕ) : Prop :=
  ∀ q, r.degree s ≤ q → ∀ x, r.center s ≤ x → x ≤ r.ceiling →
    Q.r (bell q) ((Probe.eval ℚ d T x).obj (c.defect s)) ≤ r.err s

private lemma reset {s : ℕ} (hs : m < r.degree s) : c.Ok s := by
  intro q ql x xl xu
  rw [bell_zero h.integral (c.defect_high h _ xl xu) (hs.trans_le ql)]
  exact (r.err_pos _).le

private lemma cheap {s : ℕ} (hs : r.degree (s+1) ≤ m) (ih : c.Ok s)
    (j : c.defect s ⟶ c.defect (s+1)) {q : ℤ} (ql : r.degree (s+1) ≤ q)
    {x} (xl : r.center (s+1) ≤ x) (xu : x ≤ r.ceiling) :
    Q.RCheap (bell q) ((Probe.eval ℚ d T x).map j)
      (r.factor d (r.offset s - r.offset (s+1)) * r.err s) := by
  have deg := (r.step hs).1
  refine Through.transfer _ _ (fun i => (r.floor_lt _ i).le)
    (fun i => (r.center_gap s (s+1) i).le)
    (mul_pos r.up (sub_pos.mpr (r.dec (Nat.lt_succ_self _))))
    j (r.err_pos _).le ?_ ?_ _ xl xu
  · intro w wl wu k
    rw [show bell q - 1 - k = bell (q+1+k) by unfold bell; push_cast; ring]
    exact ih _ (by omega) w wl wu
  · rcases ql.eq_or_lt with rfl|lt
    · apply Price.RCheap.tgt
      have l := c.fee s hs
      rw [eval_rcost Q _ (h.exact _)] at l
      exact l
    · exact Price.RCheap.src (ih q (by omega) _
        (fun i => (r.center_strict i (Nat.lt_succ_self _)).le) (r.center_le _))

include tax

private lemma ok (s : ℕ) : c.Ok s := by
  induction s with
  | zero => exact c.reset h (by rw [r.start]; omega)
  | succ s ih =>
    rcases lt_or_ge m (r.degree (s+1)) with hi|hs
    · exact c.reset h hi
    intro q ql x xl xu
    obtain ⟨j,e⟩ := cross (c.step s)
    have cj := c.cheap h hs ih j ql xl xu
    obtain ⟨_,_,a⟩ := T.triCat.cone ((Probe.eval ℚ d T x).map j)
    obtain ⟨iso,b⟩ := tax s hs
    refine (Price.RCheap.of_tri a cj).trans (le_trans ?_ b)
    refine add_le_add_right ?_ _
    rw [← Q.rcost_eq _ a]
    refine (e Q _ (h.exact x)).trans ?_
    have zero : Q.rcost (bell q - 1) ((Probe.eval ℚ d T x).map (F.map (K.step s))) = 0 := by
      rw [show bell q - 1 = bell (q+1) by unfold bell; push_cast; ring]
      exact bell_zero h.integral (c.delta s hs xl xu) (by omega)
    have fee := leg_cost (P := P) (t.leg s) (t.leg (s+1))
      (r.θ_anti (Nat.lt_succ_self _)).le (seq.naturality t.map s)
    rw [zero, add_zero, ← fee]
    obtain ⟨X,_,w⟩ := D.triCat.cone (t.A.step s)
    rw [Q.rcost_eq _ (h.exact x (h.display.exact w)), P.cost_eq w, ← h.display.mass]
    exact (Q.r_le_mass ..).trans
      (h.bound (fun i => (r.floor_lt _ i).le.trans (xl i)) xu (F.obj X))

include c

theorem propagate (u : ℝ) :
    Tendsto (fun n => V.rcost u (c.κ (r.last n))) atTop (𝓝 0) := by
  obtain ⟨_,_,b⟩ := h.fund
  refine b.vanish (fun n => c.defect (r.last n))
    (fun i => r.floor i + 2 * (r.slope:ℝ))
    (show 0 < (r.slope:ℝ) by exact_mod_cast r.up) ?_ u
  intro x close p
  have l (s : ℕ) : r.center s ≤ x := by
    intro i
    refine (r.center_lt s i).le.trans ?_
    have : (r.floor i : ℝ) + r.slope ≤ x i := by linarith [(abs_lt.mp (close i)).1]
    exact_mod_cast this
  have w : x ≤ r.ceiling := by
    intro i
    have : (x i : ℝ) ≤ r.floor i + 3 * (r.slope:ℝ) := by linarith [(abs_lt.mp (close i)).2]
    exact_mod_cast this
  refine lower_vanish h.integral m _ (fun n => c.defect_high h _ (l _) w) (fun q => ?_) p
  have a : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ => Q.r_nonneg ..) ?_ a
  filter_upwards [eventually_ge_atTop (m+1-q).toNat] with n hn
  exact (c.ok h tax (r.last n) q (by rw [r.degree_last]; omega) x (l _) w).trans_eq (r.err_last n)

theorem predicts (dc : P.DirectComplete) (hy : P.StrongSeq (hop r.last_strict.monotone Y)) :
    Predict P r.p (hopMap r.last_strict.monotone f) :=
  t.predict h.display dc _ r.θ_last (fun _ => (r.p_lt _).le) hy c.κ c.step
    (c.propagate h tax) c.factor

end Loop

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
