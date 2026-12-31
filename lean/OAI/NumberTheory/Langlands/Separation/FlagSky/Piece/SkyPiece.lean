module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyFresh
public import OAI.NumberTheory.Langlands.Sq.ArraySlice

/-!
# Subquotients realizing intervals of the normalized rank limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open scoped _root_.Topology NNReal ENNReal

open Filter hiding map_top map_bot map_inf map_sup

variable {A : ℕ → Stage} {X Y : Obj A}

/-- Positive-width interval in the limit with realizing sequence. -/
structure Piece (Y : Obj A) (a b : X.Lat) where
  sq : ∀ i, Sq (X.E i) (Y.E i)
  lo : X.lim (fun i => (sq i).lo) = a
  hi : X.lim (fun i => (sq i).hi) = b
  lt : rk a < rk b

namespace Piece

theorem width {a b : X.Lat} {F : ∀ i, (A i).C} (sq : ∀ i, Sq (X.E i) (F i))
    (lo : X.lim (fun i => (sq i).lo) = a) (hi : X.lim (fun i => (sq i).hi) = b) :
    Tendsto (fun i => X.mult i * len (A i).C (F i)) U.f (𝓝 (rk b - rk a)) := by
  rw [← lo, ← hi]
  refine ((X.lim.tendsto_rk _).sub (X.lim.tendsto_rk _)).congr fun i => ?_
  rw [(sq i).len_eq, mul_sub]

theorem exists_piece {a b : X.Lat} (h : a ≤ b) (h' : rk a < rk b) :
    ∃ Y, Nonempty (Piece Y a b) := by
  obtain ⟨x,rfl⟩ := X.surj a
  obtain ⟨y,rfl⟩ := X.surj b
  let sq := fun i => Sq.interval (x i ⊓ y i) (y i)
  have lo : X.lim (fun i => (sq i).lo) = X.lim x := by
    simp_rw [sq, Sq.interval_lo inf_le_right]
    exact (map_inf X.lim x y).trans (inf_eq_left.mpr h)
  have hi : X.lim (fun i => (sq i).hi) = X.lim y := by
    simp_rw [sq, Sq.interval_hi]
  have t := (width sq lo hi).eventually_const_lt (sub_pos.mpr h')
  exact ⟨⟨_, t.mono fun i hi => pos_of_mul_pos_right hi (X.mult_nonneg i)⟩,
    ⟨⟨sq, lo, hi, h'⟩⟩⟩

variable {a b : X.Lat} (P : Piece Y a b)

include P in
theorem le : a ≤ b := by
  simp only [← P.lo, ← P.hi]
  exact X.lim.mono (.of_forall fun i => (P.sq i).lo_le_hi)

def graph (x : RankIcc P.le) (y : Y.Lat) : Prop :=
  ∃ z, X.lim (fun i => (P.sq i).pull (z i)) = x.val ∧ Y.lim z = y

theorem graph_cut (z) :
    P.graph (RankIcc.cut P.le (X.lim z)) (Y.lim fun i => (P.sq i).push (z i)) := by
  refine ⟨_, ?_, rfl⟩
  simp_rw [Sq.pull_push, RankIcc.val_cut]
  simp only [← P.lo, ← P.hi, ← map_inf, ← map_sup]
  rfl

theorem graph_left (x) : ∃ y, P.graph x y := by
  obtain ⟨z,h⟩ := X.surj x.val
  have e := P.graph_cut z
  rw [h, RankIcc.cut_val] at e
  exact ⟨_, e⟩

theorem graph_right (y) : ∃ x, P.graph x y := by
  obtain ⟨z,rfl⟩ := Y.surj y
  have e := P.graph_cut (fun i => (P.sq i).pull (z i))
  simp_rw [Sq.push_pull] at e
  exact ⟨_, e⟩

variable {P} {x x' : RankIcc P.le} {y y' : Y.Lat}

theorem graph_gap (h : P.graph x y) (h' : P.graph x' y') :
    gap x x' = (rk b - rk a) * gap y y' := by
  rcases h with ⟨z,hx,rfl⟩
  rcases h' with ⟨z',hx',rfl⟩
  have e : gap x x' = gap x.val x'.val := by simp [gap, RankIcc.rk_eq]
  rw [e, ← hx, ← hx']
  refine tendsto_nhds_unique (X.lim.tendsto_gap ..)
    (((width P.sq P.lo P.hi).mul (Y.lim.tendsto_gap ..)).congr' ?_)
  filter_upwards [Y.pos] with i hi
  have hi' : Y.mult i = (len (A i).C (Y.E i))⁻¹ := by simp [Obj.mult, Obj.sb]
  rw [hi', Sq.gap_pull]
  field_simp

theorem graph_le (h : P.graph x y) (h' : P.graph x' y') :
    x ≤ x' ↔ y ≤ y' := by
  rw [← gap_eq_zero, graph_gap h h', mul_eq_zero, gap_eq_zero,
    or_iff_right (sub_pos.mpr P.lt).ne']

theorem graph_eq (h : P.graph x y) (h' : P.graph x' y') :
    x = x' ↔ y = y' := by rw [le_antisymm_iff, graph_le h h', graph_le h' h, ← le_antisymm_iff]


variable (P)

def equiv : RankIcc P.le ≃o Y.Lat where
  toFun x := (P.graph_left x).choose
  invFun y := (P.graph_right y).choose
  left_inv _ := (graph_eq (P.graph_right _).choose_spec (P.graph_left _).choose_spec).mpr rfl
  right_inv _ := (graph_eq (P.graph_left _).choose_spec (P.graph_right _).choose_spec).mp rfl
  map_rel_iff' := (graph_le (P.graph_left _).choose_spec (P.graph_left _).choose_spec).symm

theorem graph_equiv (x) : P.graph x (P.equiv x) := (P.graph_left x).choose_spec

def hom : RankHom (RankIcc P.le) Y.Lat where
  toFun := P.equiv
  map_sup' := map_sup _
  map_inf' := map_inf _
  map_top' := map_top _
  map_bot' := map_bot _
  scale := (rk b - rk a)⁻¹
  scale_nonneg := inv_nonneg.mpr (sub_pos.mpr P.lt).le
  rk_apply' x := by
    have e := graph_gap (P.graph_equiv x) (P.graph_equiv ⊥)
    simpa [gap, eq_inv_mul_iff_mul_eq₀ (sub_pos.mpr P.lt).ne'] using e.symm

def push (z : X.Lat) := P.hom (RankIcc.cut P.le z)

theorem push_lim (z) : P.push (X.lim z) = Y.lim (fun i => (P.sq i).push (z i)) :=
  (graph_eq (P.graph_equiv _) (P.graph_cut z)).mp rfl

def slot (n : ℕ) : Piece (Y.slot n) (diagCut a n) (diagCut b n) where
  sq i := (P.sq i).copiesSq _
  lo := by
    refine Eq.trans ?_ (congrArg (diagArrow X n).lift P.lo)
    rw [Arrow.lift_lim]
    congr 1
    funext i
    exact (P.sq i).copiesSq_lo
  hi := by
    refine Eq.trans ?_ (congrArg (diagArrow X n).lift P.hi)
    rw [Arrow.lift_lim]
    congr 1
    funext i
    exact (P.sq i).copiesSq_hi
  lt := by simpa using P.lt

variable {n m : ℕ}

theorem place_push (e : Fin n ↪ Fin m) (z) :
    (slotArrow Y e).lift ((P.slot n).push z) =
      (P.slot m).push ((slotArrow X e).lift z) := by
  obtain ⟨z,rfl⟩ := (X.slot n).surj z
  rw [push_lim, Arrow.lift_lim, Arrow.lift_lim, push_lim]
  congr 1
  funext i
  exact (P.sq i).tile_push (places e).cut (z i)

theorem act_push (g : ∀ i, Gate (A i).L n) (z) :
    (gateArrow Y g).lift ((P.slot n).push z) =
      (P.slot n).push ((gateArrow X g).lift z) := by
  obtain ⟨z,rfl⟩ := (X.slot n).surj z
  rw [push_lim, Arrow.lift_lim, Arrow.lift_lim, push_lim]
  congr 1
  funext i
  exact (P.sq i).onCut_push (g i) (z i)

end Piece

end OAI.NumberTheory.Langlands.Separation.FlagSky
