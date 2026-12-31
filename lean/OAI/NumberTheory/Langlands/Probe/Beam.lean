module

public import OAI.NumberTheory.Langlands.Probe.ForecastAPI
public import OAI.NumberTheory.Langlands.Price.SeqDefs
import OAI.NumberTheory.Langlands.Probe.MeshPlans
import OAI.NumberTheory.Langlands.DG.SeqPost
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.Price.RCost

/-!
# Detecting strong sequences by a probe

A finite battery of point evaluations detects `StrongSeq`, for any
high enough tail of evaluation ticks. In fact to recover a small
object reading at one floor it suffices to have small readings (at
finitely many translates of that floor) on the battery. Pass to a
coarse mesh by `Sends.r_le`; use *pointwise* cuts on the mesh.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Limits DG

set_option backward.isDefEq.lazyProjDelta false

/-- Battery estimate. -/
def Lamps {I : Type} {C D : TriCat.{0}} (P : Price C) (Q : Price D)
    (F : I → C ⥤ D) (s : Set I) : Prop :=
  ∃ (n : ℕ) (a K : ℝ), 0 < K ∧ ∀ (X : C) (p ε : ℝ), 0 ≤ ε →
    (∀ i ∈ s, ∀ l : Fin n, Q.r (p+a+l.val/2) ((F i).obj X) ≤ ε) → P.r p X ≤ K * ε

section Mesh

variable {ι : Type} {d : ι → ℕ} {A D : TriCat.{0}} {Δ : (ι → ℤ) → D ⥤ A}
    {P : Price A} {Q : Price D}


private lemma lampsCut (b : Boxed d Δ) (x) (P : Price A) (p : ℝ) (X : D) :
    ∃ H L, D.ext H X L ∧ ∀ y ∈ box d x,
      P.IsCut p ((Δ y).obj H) ((Δ y).obj X) ((Δ y).obj L) := by
  obtain ⟨H,L,t,u,v⟩ := b.cut x P.toCuts p X
  exact ⟨H,L,t,fun y m => ⟨u y m,v y m,t.map (b.exact y)⟩⟩

variable [Fintype ι] {z : ι → ℂ} {e : ℝ} {cost : ℝ → ℝ}
  (b : Boxed d Δ) (m : MeshAccuracy d Δ P Q z e cost)
  {x R} (near : Near z x R)

include b m near

private lemma lampsHigh (n : ℕ) (a p ε : ℝ) (pos : 0 ≤ ε)
    (len : p+1 ≤ a+n/2 - left d z (realInt x) - e)
    (X : D) (hi : ∀ y ∈ box d x, P.High a ((Δ y).obj X))
    (test : ∀ y ∈ box d x, ∀ l : Fin n, P.r (a-1/4+l.val/2) ((Δ y).obj X) ≤ ε) :
    Q.r p X ≤ n * cost R * (1/4)⁻¹ * ε := by
  induction n generalizing a X with
  | zero =>
    have h := m.recover_ge x (fun y ym => P.high_ge (hi y ym))
    rw [Q.r_ge (h.weaken (by push_cast at len; linarith))]
    simp
  | succ n ih =>
    obtain ⟨H,L,t,c⟩ := lampsCut b x P (a+1/2) X

    rw [Nat.cast_succ,add_mul,add_mul,add_mul,one_mul]
    refine (Q.r_triangle p t).trans (add_le_add
      (ih (a+1/2) (by push_cast at len; linarith) H (fun y ym => (c y ym).high) ?_) ?_)
    · intro y ym l
      have g := test y ym l.succ
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one,
        show a-1/4+((l.val:ℝ)+1)/2 = a+1/2-1/4+l.val/2 by ring,
        P.r_split _ (c y ym)] at g
      exact le_of_add_le_of_nonneg_left g (P.r_nonneg ..)
    · rw [mul_assoc]
      refine (Q.r_le_mass ..).trans (m.recover_mass near _ (by positivity) (fun y ym => ?_))
      have g := test y ym 0
      rw [Fin.val_zero, Nat.cast_zero, zero_div, add_zero, P.r_split _ (c y ym)] at g
      refine le_trans (P.mass_le_r_margin (δ := 1/4) (by norm_num) (by norm_num) ?_)
        (mul_le_mul_of_nonneg_left (le_of_add_le_of_nonneg_right g (P.r_nonneg ..)) (by positivity))
      rw [sub_add_cancel,show a-1/4+1-1/4 = a+1/2 by ring]
      exact ⟨P.high_ge ((c y ym).high_B (hi y ym)), (c y ym).low⟩

lemma MeshAccuracy.lamps : Lamps Q P Δ (box d x) := by
  let a := - right d z (realInt x) - e
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * (1 - a + left d z (realInt x) + e))
  refine ⟨n,a-1/4,max (n * cost R * (1/4)⁻¹) 1,lt_of_lt_of_le one_pos (le_max_right ..),
    fun X p ε pos test => ?_⟩
  obtain ⟨H,L,t,c⟩ := lampsCut b x P (p+a) X
  refine (Q.r_triangle p t).trans ?_
  have h := m.recover_low x (fun y ym => (c y ym).low)
  rw [Q.r_low (Q.low_mono h (by dsimp [a]; linarith)), add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
  refine lampsHigh b m near n (p+a) p ε pos (by linarith) H (fun y ym => (c y ym).high) ?_
  intro y ym l
  have g := test y ym l
  rw [← add_sub_assoc,P.r_split _ (c y ym)] at g
  exact le_of_add_le_of_nonneg_left g (P.r_nonneg ..)

end Mesh


section Rational

variable [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI]
  {ι : Type} [Fintype ι] {d : ι → ℕ} {A : DGCat.{0}} [Stable A]
  {P : Price A.triCat} {V} {z : ι → ℂ}

lemma View.lamps (v : View d (tests ℚ d A) P V) (hc : P.Complete)
    (hz : z ∈ upper) (L : ι → ℚ) :
    ∃ s ⊆ Set.Ici L, s.Finite ∧ Lamps (V z) P (tests ℚ d A) s := by
  obtain ⟨B,_,high,h⟩ := exists_slippage_table d (rate d)
  obtain ⟨u,o,t,_⟩ := Zoom.exists_at hz L (B.height_pos 1)
  obtain ⟨R,near,-⟩ := exists_temperate (u.param z) 0
  have g := h 1 one_pos _ t
  have f := meshForecast d (A := A) ⟨P,hc⟩
  have m := (f.from_view v u hz).matching (slippage_nonneg d (u.param_mem hz)) g
  have ac := f.accuracy (fun i => (high 1).trans (t i)) (le_min_iff.mp g).1
  obtain ⟨n,a,K,k,w⟩ := ac.lamps (BoxedAPI.boxed d A) near
  refine ⟨_,?_,(box_finite d 0).image u.index,n,a,K,k,fun X p ε pos test =>
    (m.sends.r_le le_rfl m.exact m.charge _ _).trans (w _ p ε pos (fun y ym l => ?_))⟩

  · rintro _ ⟨y,ym,rfl⟩ i
    rw [u.index_apply,o]
    exact le_add_of_nonneg_left (mul_nonneg (u.pos i).le
      (Int.cast_nonneg (box_zero.mp ym i).1))
  · have q := test _ ⟨y,ym,rfl⟩ l
    rw [tests, ← u.eval_mesh] at q
    exact q

end Rational


section Strong

open Filter Topology

variable {I : Type} {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat} {F : I → Enh C D}
    {s : Set I}

private lemma delta {K ε : ℝ} (k : 0 < K) (p : 0 < ε) :
    ∃ δ > (0 : ℝ), K * δ < ε := by
  obtain ⟨δ,a,b⟩ := exists_between (div_pos p k)
  exact ⟨δ,a,(lt_div_iff₀' k).mp b⟩

lemma Lamps.detects (lamps : Lamps P Q (fun i => (F i).h) s) (fin : s.Finite)
    {X : Diag seq C} (test : ∀ i ∈ s, Q.StrongSeq ((F i).comp X)) :
    P.StrongSeq X := by
  obtain ⟨n,a,K,k,w⟩ := lamps
  have := fin.fintype
  constructor
  · intro p ε pos
    obtain ⟨δ,d,h⟩ := delta k pos
    have g := eventually_all.mpr fun (u : s × Fin n) =>
      (test u.1 u.1.property).cauchy (p+a+u.2.val/2) δ d
    filter_upwards [g] with i hi
    intro j hij
    obtain ⟨_,_,t⟩ := C.triCat.cone (X.go hij)
    rw [P.rcost_eq _ t]
    refine lt_of_le_of_lt (w _ p _ d.le fun y ym l => ?_) h
    have z := hi (⟨y,ym⟩,l) hij
    rw [DGCat.Obj.comp_go,Q.rcost_eq _ ((F y).exact t)] at z
    exact z.le
  · choose b c h using fun (y : s) => (test y y.property).compact
    obtain ⟨x,u⟩ := (Set.finite_range fun yl : s × Fin n => b yl.1 - a - yl.2.val/2).bddBelow
    obtain ⟨z,v⟩ := (Set.finite_range fun yl : s × Fin n => c yl.1 - a - yl.2.val/2).bddAbove
    refine ⟨x,z,fun p hp => tendsto_order.2 ⟨fun _ neg =>
      Eventually.of_forall fun _ => lt_of_lt_of_le neg (P.r_nonneg ..), fun ε pos => ?_⟩⟩
    obtain ⟨δ,d,e⟩ := delta k pos
    have tail (yl : s × Fin n) : p+a+yl.2.val/2 ∉ Set.Icc (b yl.1) (c yl.1) := by
      rintro ⟨bl,ch⟩
      apply hp
      constructor <;> linarith [u (Set.mem_range_self yl), v (Set.mem_range_self yl)]
    have g (yl : s × Fin n) := (tendsto_order.1 (h yl.1 _ (tail yl))).2 _ d
    filter_upwards [eventually_all.mpr g] with i hi
    exact lt_of_le_of_lt (w _ p _ d.le fun y ym l => (hi (⟨y,ym⟩,l)).le) e

open scoped ZeroObject in
lemma Lamps.zero (lamps : Lamps P Q (fun i => (F i).h) s)
    {X : C.Obj} (test : ∀ i ∈ s, IsZero ((F i).ob X)) : IsZero X := by
  rw [← P.mass_eq_zero_iff]
  refine le_antisymm ?_ (P.mass_nonneg _)
  rw [← P.mass_zero]
  obtain ⟨_,_,_,_,w⟩ := lamps
  exact P.mass_le_of_r_le fun p => (w _ _ 0 le_rfl fun i m _ =>
    (Q.r_le_mass ..).trans_eq (Q.mass_of_isZero (test i m))).trans (by
      rw [mul_zero]
      exact P.r_nonneg ..)

end Strong
end OAI.NumberTheory.Langlands.Probe
