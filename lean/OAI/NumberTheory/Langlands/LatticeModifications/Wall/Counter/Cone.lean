module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Costs.RowCosts
public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.LatticeModifications.Direction
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.LinearAlgebra.Langlands.PointedCone.ConeOpen
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The price cone of a counter

A price consists of nonnegative widths and a nonnegative vertical fee.
It must satisfy one further positivity constraint: after correction by
the fee, the width class is weakly positive. Interior prices are defined
similarly. "Healthy" says in particular that for all-positive widths one
can choose fees giving interior positivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open LinearAlgebra.Langlands

open AG Lab Filter Topology

variable {R : Roster} {S : Shape R} {σ : Type} (Q : Counter S σ)

def Gold (z : Q.ι → ℝ) : Prop :=
  (∀ i, 0 < Q.width z i) ∧
  (∀ a : Q.M.param.Touch, 0 < a.eval (Q.fee z)) ∧
  Q.H z ∈ Q.M.special.gd.positive

def Silver (z : Q.ι → ℝ) : Prop :=
  0 ≤ Q.width z ∧
  VDivR.Effective (Q.fee z) ∧
  Q.H z ∈ Q.M.special.gd.weak

def Hot (z : Q.ι → ℝ) : Prop :=
  0 ≤ Q.width z ∧
  (∀ a : Q.M.param.Touch, 0 < a.eval (Q.fee z)) ∧
  Q.H z ∈ Q.M.special.gd.positive

def Live (z : Q.ι → ℝ) := Q.Silver z ∧ Q.width z ≠ 0

def HasAccess (w : σ → ℝ) : Prop := ∃ d, Q.L w - Q.M.cl d ∈ Q.M.special.gd.positive

structure Healthy : Prop where
  nonempty : Nonempty σ
  good : Q.M.param.Good
  rows : Nonempty Q.M.param.Rows
  weak {w} : 0 ≤ w → Q.L w ∈ Q.M.special.gd.weak
  access : Q.HasAccess 1

variable {Q} {x y : Q.ι → ℝ} {w : σ → ℝ}

lemma Gold.hot (p : Q.Gold x) : Q.Hot x :=
  ⟨fun i => (p.1 i).le,p.2⟩

lemma Silver.add (p : Q.Silver x) (q : Q.Silver y) : Q.Silver (x+y) := by
  rw [Silver,map_add,map_add,map_add]
  exact ⟨add_nonneg p.1 q.1, p.2.1.add q.2.1, Q.M.special.gd.weak.add_mem p.2.2 q.2.2⟩

lemma Silver.smul (p : Q.Silver x) {r : ℝ} (hr : 0 ≤ r) : Q.Silver (r • x) := by
  rw [Silver,map_smul,map_smul,map_smul]
  exact ⟨smul_nonneg hr p.1,p.2.1.smul hr,Q.M.special.gd.weak.smul_mem hr p.2.2⟩

lemma Hot.add (p : Q.Hot x) (q : Q.Silver y) : Q.Hot (x+y) := by
  rw [Hot,map_add,map_add,map_add]
  refine ⟨add_nonneg p.1 q.1,fun a => ?_,PointedCone.add_mem_algInterior p.2.2 q.2.2⟩
  rw [map_add]
  exact add_pos_of_pos_of_nonneg (p.2.1 a) (a.eval_nonneg q.2.1)

lemma Hot.smul (p : Q.Hot x) {r : ℝ} (hr : 0 < r) : Q.Hot (r • x) := by
  rw [Hot,map_smul,map_smul,map_smul]
  exact ⟨smul_nonneg hr.le p.1,fun a => by rw [map_smul]; exact mul_pos hr (p.2.1 a),

    Q.M.special.gd.positive.smul_mem hr p.2.2⟩

lemma Gold.add (p : Q.Gold x) (q : Q.Silver y) : Q.Gold (x+y) :=
  ⟨fun i => by rw [map_add]; exact add_pos_of_pos_of_nonneg (p.1 i) (q.1 i),
    (p.hot.add q).2⟩

lemma Gold.smul (p : Q.Gold x) {r : ℝ} (hr : 0 < r) : Q.Gold (r • x) :=
  ⟨fun i => by rw [map_smul]; exact mul_pos hr (p.1 i), (p.hot.smul hr).2⟩

lemma Live.add_silver (p : Q.Live x) (q : Q.Silver y) : Q.Live (x+y) :=
  ⟨p.1.add q,fun h => p.2 (((add_eq_zero_iff_of_nonneg p.1.1 q.1).mp
    ((Q.width.map_add x y).symm.trans h)).1)⟩

lemma Live.add (p : Q.Live x) (q : Q.Live y) : Q.Live (x+y) := p.add_silver q.1

lemma Live.smul (p : Q.Live x) {r : ℝ} (hr : 0 < r) : Q.Live (r • x) :=
  ⟨p.1.smul hr.le, by rw [map_smul]; exact smul_ne_zero hr.ne' p.2⟩

namespace Healthy

variable (h : Q.Healthy)
include h

lemma full : Q.costs.Full := Costs.full_of_rows h.good h.rows.some

lemma hot_silver (hx : Q.Hot x) : Q.Silver x :=
  ⟨hx.1,h.rows.some.effective (fun _ => (hx.2.1 _).le), GD.positive_weak hx.2.2⟩

lemma gold_silver (p : Q.Gold x) : Q.Silver x := h.hot_silver p.hot


lemma gold_live (p : Q.Gold x) : Q.Live x :=
  ⟨h.gold_silver p, fun e => (p.1 h.nonempty.some).ne (congrFun e _).symm⟩

lemma hor_silver (hw : 0 ≤ w) : Q.Silver (Q.hor w) := by
  rw [Silver,width_hor,fee_hor,H_hor]
  exact ⟨hw,VDivR.effective_zero,h.weak hw⟩

lemma hor_live (hw : 0 ≤ w) (nw : w ≠ 0) : Q.Live (Q.hor w) :=
  ⟨h.hor_silver hw, by rw [width_hor]; exact nw⟩

end Healthy

private lemma touch_iff (r : Q.M.param.Rows) (d) :
    (∀ a : Q.M.param.Touch, 0 < a.eval d) ↔ (∀ i, 0 < r.val i d) := by
  refine ⟨fun hd i => hd (r.row i), fun hd a => ?_⟩
  have f : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i, c < r.val i d :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hd i))
  obtain ⟨c,hc,k⟩ := (eventually_mem_nhdsWithin.and f).exists
  have t := a.eval_nonneg (r.effective (d := d - c • VDivR.scalar _)
    (fun i => by simpa [sub_nonneg] using (k i).le))
  simp only [map_sub,map_smul,a.eval_scalar,smul_eq_mul,mul_one,sub_nonneg] at t
  exact lt_of_lt_of_le hc t

namespace Healthy
variable (h : Q.Healthy)
include h

lemma hot_exists (hw : 0 ≤ w) (aw : Q.HasAccess w) : ∃ z, Q.width z = w ∧ Q.Hot z := by
  obtain ⟨d,p⟩ := aw
  obtain ⟨r⟩ := h.rows
  obtain ⟨m,b⟩ := (Set.finite_range fun i => -r.val i d).bddAbove
  refine ⟨Q.paint (w, d + (m+1) • VDivR.scalar _),rfl,hw,?_,?_⟩
  · rw [fee_paint Q h.full,touch_iff r]
    intro i
    simp only [map_add,map_smul,r.val_scalar,smul_eq_mul,mul_one]
    have : -r.val i d ≤ m := b ⟨i,rfl⟩
    linarith
  · simpa [H_apply, fee_paint Q h.full]

lemma gold_exists : ∃ z, Q.Gold z := by
  obtain ⟨z,e,p⟩ := h.hot_exists (show 0 ≤ (1 : σ → ℝ) from fun _ => zero_le_one) h.access
  exact ⟨z,fun i => by rw [e]; exact zero_lt_one, p.2⟩

variable [Finite σ]

lemma open_gold : IsOpen {x | Q.Gold x} := by
  obtain ⟨r⟩ := h.rows
  simp only [Gold,touch_iff r,Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite ?_).inter ((isOpen_iInter_of_finite ?_).inter
    (PointedCone.open_algInterior Q.H))
  · intro i
    exact isOpen_lt continuous_const ((continuous_apply i).comp
      (Q.width (A:=ℝ)).continuous_of_finiteDimensional)
  · intro i
    exact isOpen_lt continuous_const ((r.val i).comp Q.fee).continuous_of_finiteDimensional


lemma closed_silver : IsClosed {x | Q.Silver x} := by
  obtain ⟨r⟩ := h.rows
  have e d : VDivR.Effective d ↔ ∀ i, 0 ≤ r.val i d := ⟨r.nonneg,r.effective⟩
  simp only [Silver,e,GD.mem_weak,Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const (Q.width (A:=ℝ)).continuous_of_finiteDimensional).inter
    ((isClosed_iInter (fun i => isClosed_le continuous_const
        ((r.val i).comp Q.fee).continuous_of_finiteDimensional)).inter
      (isClosed_iInter fun (b : Q.M.special.gd.Bill) => isClosed_le continuous_const
        (b.eval.comp Q.H).continuous_of_finiteDimensional))

end Healthy

variable [Finite σ]

open Classical in
def cone (Q : Counter S σ) : Lab Q.ι :=
  if h : Q.Healthy then
    { Pos := Q.Gold
      add := fun p q => p.add (h.gold_silver q)
      smul := fun hr p => p.smul hr
      exists_pos := h.gold_exists
      isOpen := h.open_gold }
  else orthant Q.ι

namespace Healthy

variable (h : Q.Healthy)
include h

lemma pos : Q.cone.Pos x ↔ Q.Gold x := by
  rw [cone,dite_eq_left h]

lemma nn : Q.cone.NN x ↔ Q.Silver x := by
  refine ⟨fun z => closure_minimal (fun y hy => h.gold_silver (h.pos.mp hy)) h.closed_silver z, fun p => ?_⟩
  obtain ⟨y,q⟩ := h.gold_exists

  have t : Tendsto (fun r : ℝ => r • y + x) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun r : ℝ => r • y + x) by fun_prop).tendsto 0
  exact mem_closure_of_tendsto t (eventually_mem_nhdsWithin.mono fun _ hr =>
    h.pos.mpr ((q.smul hr).add p))

end Healthy

@[instance_reducible] def dir (Q : Counter S σ) : Direction (orthant σ) where
  desk := Q.desk
  cone := Q.cone
  old := Route.ofRat Q.hor

lemma dir_old_vec : Q.dir.old.vec = Q.hor := by
  change rx Q.hor = Q.hor
  apply LinearMap.ext
  intro x
  exact congrFun (dense_qr.equalizer (rx Q.hor).continuous_of_finiteDimensional
    (Q.hor (A := ℝ)).continuous_of_finiteDimensional (funext fun _ => by simp)) x

lemma Healthy.valid (h : Q.Healthy) : Q.dir.Valid where
  zero := show (cx (rx Q.hor)) 0 = 0 by simp
  safe := by
    change (Route.ofRat Q.hor).Safe _ Q.cone
    refine Route.safe_ofRat _ fun x p => h.nn.mpr ?_
    rw [← hor_qr]
    exact h.hor_silver (orthant_nn.mp p.nn)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

