module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Watt
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb.Flame
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Transferring gated slit tests

The current in year coordinates (`yard`) tends to the current
through a slit in the step action.  One can both take the limit of
year inequalities, and pass from finite coupon tests to the
effective kernel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Filter Sweep Bench
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {B : I → Bench}
    {s : Setting U B} [Serre.Available.{0}]
    (w : s.Watts) (a : thread U B)

lemma watts_sub (X : s.E) (J : ∀ i, Sb (X.rep i)) :
    (w.right a).sub (s.plan.sub X J) =
      s.plan.sub (w.right a X) (fun i => ((w i).T.right (a.1 i)).sub (J i)) := by
  refine (s.plan.desc_sub _ (w.rise a).inverts _ _).trans ?_
  refine (s.plan.into_sub _ (w.rise a).ok _).trans ?_
  refine s.plan.sub_congr _ (fun i => ?_)
  rw [(s.plan.eval_exact i).seq_sub, s.plan.eval_rawSub]

/-- `watts_sub` for the stage action. -/
lemma stage_sub (X : s.E) (J : ∀ i, Sb (X.rep i)) :
    (w.stage.right a).sub (s.plan.sub X J) =
      s.plan.sub (w.stage X a) (fun i => ((w i).T.right (a.1 i)).sub (J i)) := by
  exact (congrArg Mor.range (w.stage_aid (s.plan.sub X J).incl a)).trans
    (watts_sub w a X J)

variable {y : thread U B} (p : Bulb y) (v : s.E)

def fil (i : I) : Mor (p.lamp.1 i) (y.1 i ⊗ₒ p.dress.1 i) :=
  (fiber U B i).map p.eta

lemma stage_circuit :
    circuit w.stage v p.eta =
      s.plan.map _ _ (fun i => circuit (w i).T (v.rep i) (fil p i)) := by
  have h : (w.stage.assoc v y p.dress).inv =
      s.plan.map _ _ (fun i => ((w i).T.assoc (v.rep i) ..).inv) := rfl
  rw [circuit, w.stage_map_aid, h, ← s.plan.map_seq]
  rfl

lemma tendsto_gap (J K : ∀ i, Sb (v.rep i)) :
    Tendsto (fun i => gap (J i) (K i)) U.f (𝓝 (gap (s.plan.sub v J) (s.plan.sub v K))) := by
  rw [gap, ← s.plan.sub_inf]
  exact ((U.ranked_transfers _).sb v _).sub ((U.ranked_transfers _).sb v _)

lemma tendsto_current (J : ∀ i, Sb (v.rep i))
    (K : ∀ i, Sb ((w i).T (v.rep i) (y.1 i))) :
    Tendsto (fun i => current (w i).T (fil p i) (J i) (K i)) U.f
      (𝓝 (current w.stage p.eta (s.plan.sub v J) (s.plan.sub (w.stage v y) K))) := by
  rw [current, stage_circuit, stage_sub, stage_sub, ← s.plan.sub_push]
  exact tendsto_gap ..

variable (x : thread U B) (r : ∀ i, Source (s.H i))

def panel : Sb (s.see x) :=
  s.plan.sub _ fun i => slit (s.eye i) (r i) (x.1 i)

abbrev kernel (K : Sb (s.see (x ⊗ₒ y))) : Sb (w.stage (s.see x) y) :=
  (w.zip y x).hom.pull K

theorem tendsto_yard (hr : ∀ᶠ i in U.f, Stable (w i) (r i))
    (K : ∀ i, Sb ((s.eye i).eval (x.1 i ⊗ₒ y.1 i))) :
    Tendsto (fun i => yard (w i) (r i) (fil p i) (K i)) U.f
      (𝓝 (current w.stage p.eta (panel x r)
        (kernel w x (s.plan.sub (s.see (x ⊗ₒ y)) K)))) := by
  have hz : (w.zip y x).hom =
      s.plan.map (w.stage (s.see x) y) (s.see (x ⊗ₒ y))
        (fun i => ((w i).move (x.1 i) (y.1 i)).hom) := rfl
  erw [kernel, hz, ← s.plan.sub_pull, panel]
  refine (tendsto_current ..).congr' (hr.mono fun i h => ?_)
  exact current_move (w i) (fil p i) h (K i)

omit [Serre.Available] in
private lemma cost {C : Ac} [Abel C] [Measured C]
    {F : AF C C} {r : ℝ} (h : F.Scales r)
    {X} (J K : Sb X) : gap (F.sub J) (F.sub K) = r * gap J K := by
  rw [gap, ← h.exact.sub_inf, Sb.rk_eq, Sb.rk_eq, h.sb_mul, h.sb_mul, ← mul_sub]
  rfl

lemma current_le (J : Sb (s.see x)) (K L : Sb (s.see (x ⊗ₒ y))) :
    current w.stage p.eta J (kernel w x L) ≤
      current w.stage p.eta J (kernel w x K) + Thread.wt p.dress * gap K L := by
  refine (gap_triangle _ ((w.stage.right p.dress).sub (kernel w x K)) _).trans
    (add_le_add le_rfl ?_)
  rw [cost (w.stage_scales _)]
  exact mul_le_mul_of_nonneg_left ((w.zip _ _).hom.gap_pull ..) (w.stage_scales _).nonneg

theorem flame (K : Sb (s.see (x ⊗ₒ y))) {δ : ℝ}
    (hr : ∀ᶠ i in U.f, Stable (w i) (r i)) (hp : Thread.wt p.lamp = 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ L,
      gap K (s.plan.sub (s.see (x ⊗ₒ y)) L) ≤ ε ∧
      ∀ᶠ i in U.f, (1-δ) * rk (panel x r) - ε ≤ yard (w i) (r i) (fil p i) (L i)) :
    p.Flame w.stage δ (panel x r) (kernel w x K) := by
  have hp' : rk ((w.stage.right p.lamp).sub (panel x r)) = rk (panel x r) := by
    rw [Sb.rk_eq, (w.stage_scales p.lamp).sb_mul, hp, one_mul]; rfl
  rw [Bulb.Flame, hp']
  apply le_of_forall_pos_le_add
  intro e he
  let ε := e / (Thread.wt p.dress + 1)
  have nn := (w.stage_scales p.dress).nonneg
  have pos : 0 < Thread.wt p.dress + 1 := add_pos_of_nonneg_of_pos nn zero_lt_one
  obtain ⟨L, lh, i⟩ := h ε (div_pos he pos)
  refine (sub_le_iff_le_add.mp (ge_of_tendsto (tendsto_yard w p x r hr L) i)).trans ?_
  refine (add_le_add ((current_le w p x (panel x r) K _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left lh nn))) le_rfl).trans ?_
  rw [add_assoc, ← add_one_mul, mul_comm, div_mul_cancel₀ _ pos.ne']
  exact le_refl _

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
