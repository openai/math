module

public import OAI.NumberTheory.ShaFiniteness.Tape.Growth
public import OAI.NumberTheory.ShaFiniteness.Tape.LossCompare

/-!
# Continuity in histories

A useful shortcut to width-uniform control: when comparing two ordered systems
of lattices, both the degree changes and the solution distances (via prefix
restriction and asymptotic growth) are bounded by degree change at top. Compare
two histories via a third using infima of corresponding cut pairs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open Filter Topology OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj Tower

variable {D : Script} {S : Square D} (t : Tape S)

open scoped Proof

def Near (A B : t.Hist) (r : ℝ) : Prop :=
  ∃ C, (∀ v, t.lat C v ≤ t.lat A v) ∧ (∀ v, t.lat C v ≤ t.lat B v) ∧
    (t.deg A ⊤ - t.deg C ⊤) + (t.deg B ⊤ - t.deg C ⊤) ≤ r

theorem near_self (A) : t.Near A A 0 :=
  ⟨A,fun _ => le_rfl,fun _ => le_rfl,by simp⟩

variable {t}

theorem Near.mono {A B r} (h : t.Near A B r) {s} (le : r ≤ s) : t.Near A B s := by
  obtain ⟨C,a,b,k⟩ := h
  exact ⟨C,a,b,k.trans le⟩

variable (t) [t.HasCharts] [t.Register] [t.Low]

theorem red_le_top (X v) : t.red v X ≤ t.red v ⊤ := by
  by_cases h : t.Adm X
  · exact t.red_mono' v h t.cheap_top'.adm le_top
  · rw [red,ite_eq_right h]
    exact bot_le

theorem sol_growth' (B) : Tendsto (fun w => len (t.sol B w) - w) atTop (𝓝 (t.deg B ⊤)) := by
  simpa only [len_top,sec_top,mul_one] using t.sec_growth' B t.cheap_top'.small

theorem dist_sol_of_le {A B} (h : ∀ v, t.lat A v ≤ t.lat B v) (w) :
    dist (t.sol A w) (t.sol B w) ≤ t.deg B ⊤ - t.deg A ⊤ := by
  apply ge_of_tendsto ((t.sol_growth' B).sub (t.sol_growth' A))
  filter_upwards [eventually_ge_atTop w] with s hs
  rw [← t.prefixClosed_sol' A hs, ← t.prefixClosed_sol' B hs,
    sub_sub_sub_cancel_right,← dist_rank_of_le (t.sol_le_of_lat_le h s)]
  exact Obj.Hom.dist_comap_le ..

variable {t}

theorem Near.sol {A B r} (h : t.Near A B r) (w) :
    dist (t.sol A w) (t.sol B w) ≤ r := by
  obtain ⟨C,a,b,k⟩ := h
  exact (dist_triangle_left _ _ (t.sol C w)).trans
    ((add_le_add (t.dist_sol_of_le a w) (t.dist_sol_of_le b w)).trans k)

theorem Near.deg {A B r} (h : t.Near A B r) (X) :
    |t.deg A X - t.deg B X| ≤ r := by
  obtain ⟨C,a,b,k⟩ := h
  have d := add_le_add (t.deg_diff_mono a (t.red_le_top X)) (t.deg_diff_mono b (t.red_le_top X))
  exact abs_le.mpr (by constructor <;> linarith [t.deg_mono a X,t.deg_mono b X])

variable (t)

theorem deg_cons_top' {m : Move D.K t.Cut} (h : t.Adm m.X) (B) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - m.cost * (1 - len m.X) := by
  rw [t.deg_cons_rank (t.red_le_top ..),rank_red _ t.cheap_top'.adm,rank_red _ h,len_top]

theorem lat_cons_mono {A B} (h : ∀ v, t.lat A v ≤ t.lat B v)
    (m : Move D.K t.Cut) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (le : X ≤ Y) (v) :
    t.lat ({m with X} :: A) v ≤ t.lat ({m with X := Y} :: B) v := by
  classical
  simp only [lat_cons]
  split
  · exact Sub.move_mono (t.red_mono' v hX hY le) _ (h v)
  · exact h v

variable {t}

theorem Near.cons {A B r} (h : t.Near A B r)
    (m : Move D.K t.Cut) {X Y} (hX : t.Adm X) (hY : t.Adm Y) :
    t.Near ({m with X} :: A) ({m with X := Y} :: B) (m.cost * dist X Y + r) := by
  obtain ⟨C,a,b,k⟩ := h
  obtain ⟨x,hx,lx,-⟩ := t.read_seq hX
  obtain ⟨y,hy,ly,-⟩ := t.read_seq hY
  have had : t.Adm (X ⊓ Y) :=
    t.isClosed_adm.mem_of_tendsto ((continuous_inf.tendsto (X,Y)).comp (lx.prodMk_nhds ly))
      (Eventually.of_forall fun n => (t.small_inf' (hx n) (hy n)).adm)
  refine ⟨_,t.lat_cons_mono a m had hX inf_le_left,t.lat_cons_mono b m had hY inf_le_right,?_⟩
  rw [t.deg_cons_top' hX, t.deg_cons_top' had, t.deg_cons_top' hY,
    dist_eq_d1,d1,gap_eq,gap_eq,inf_comm Y X]
  unfold Move.cost
  dsimp only
  linarith

variable (t)

theorem near_instCut {B : t.Hist} (hB : B.On t.Adm) {δ} {f : t.Cut → t.Cut}
    (h : B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ)) :
    t.Near (B.instCut f) B (B.cost * δ) := by
  induction B with
  | nil => simpa using t.near_self []
  | cons m B ih =>
    rw [History.instCut_cons,History.cost_cons,add_mul]
    exact ((ih hB.tail h.tail).cons m h.head.1 hB.head).mono
      (add_le_add (mul_le_mul_of_nonneg_left h.head.2.le m.cost_nonneg) le_rfl)

namespace Proof

scoped instance trend : t.Trend where
  sec_growth := t.sec_growth'
  close_history {B} hB {ε} hε := by
    have h : 0 < B.cost + 1 := add_pos_of_nonneg_of_pos B.cost_nonneg zero_lt_one
    refine ⟨ε / (B.cost + 1), div_pos hε h, fun _ hf => ?_⟩
    have k : B.cost * (ε / (B.cost + 1)) < ε := by
      rw [← mul_div_assoc,div_lt_iff₀ h]
      linarith
    have n := t.near_instCut hB hf
    exact ⟨fun w => (n.sol w).trans_lt k,fun X => (n.deg X).trans_lt k⟩

end Proof
end OAI.NumberTheory.ShaFiniteness.Tape
