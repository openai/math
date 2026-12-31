module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller.Couple
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Average
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Levels
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ChangeLetter
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Levels.LevelPredict
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.FinLaw.Integer
import OAI.NumberTheory.Langlands.FinLaw.EntropyPi
import OAI.NumberTheory.Langlands.EN.FinitePiece

/-!
# Thermal estimates

`Box.drift`: displacement under controlled translation. Predict the
new bin using the current one and a carry of small entropy.

`Levels.transfer`: the relation at different box levels, using the
`predict` estimate under our alignment coupling. We allow a shift on both,
as needed for the smooth thermal.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab Controller
open FinLaw (unif)

variable {ι : Type} [Fintype ι] {b b' : Box ι} {M : Lab finiteKit}
variable {H : Geo finiteKit} {w T ε R : ℝ}

/-- Bin reading. -/
def Box.piece (b : Box ι) : Piece b.noise.lab b.hot := ⟨_, b.read⟩

lemma Box.piece_apply (n : b.Noise) : b.piece n = b.bin n := rfl

lemma Box.pre_read (b : Box ι) : b.pre H T = readLine H b.piece T := rfl


private lemma metric_bound {r n h : ℝ} (ht : 0 ≤ T) (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hr : r ≤ n * (4096 * h ^ (2 / 3:ℝ))) :
    2 * √r * T * √w ≤ 128 * (n + 1) * h ^ (1 / 3:ℝ) * T * √w := by
  have e : h ^ (2 / 3:ℝ) = (h ^ (1 / 3:ℝ)) ^ 2 := by rw [← Real.rpow_mul_natCast hh]; norm_num
  have rs : √r ≤ 64 * (n + 1) * h ^ (1 / 3:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hr.trans ?_⟩
    rw [mul_pow, mul_pow, e]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  linear_combination 2 * T * √w * rs



lemma Box.drift_le [ReadingComparisonResults] (g : Good H w) (ht : 0 ≤ T) 
    {y : State H M} (hy : LowAll y 0)
    (s : M → b.Noise) {h : ℝ} (hh : 0 ≤ h)
    (cost : ∀ i, ∃ d : M → ℝ, (∀ m, (b i).At (s m i) (d m)) ∧
      (unif M).expect (fun m => |d m|) ≤ h) :
    displacement (drift b.noise s) (b.thermal H T ⊗ₑ y) ≤
      128 * (Nat.card ι + 1) * h ^ (1 / 3:ℝ) * T * √w := by
  let := g.split
  let := g.control
  rw [Box.thermal_eq]
  refine (Controller.drift_le _ _ _ _ _).trans ?_

  choose d hd mean using cost
  let D := drift b.noise s
  let Ω := b.noise.lab.prod M
  let P := unif Ω
  let z (a : Ω) (i : ι) := carry ((b i).pt (a.1 i)) (d i a.2)
  have pt (a : Ω) i : (b i).At ((D a).1 i) ((b i).pt (a.1 i) + d i a.2) :=
    ((b i).at_pt _).add (hd i _)
  have bound i : P.expect (fun a => |(z a i:ℝ)|) ≤ h := by
    rw [show P.expect _ = P.expect (fun a => |d i a.2|) from
      mean_carry (fun a : Ω => (b i).pt (a.1 i)) _ D.toEquiv
        (fun a => (pt a i).cong.mono (ticks_le (b i).w_tick)) (fun _ => rfl)]
    have e := mean i
    rwa [← (Piece.snd b.noise.lab M).map_unif, FinLaw.expect_map] at e

  let p := b.piece.comp (.fst b.noise.lab M)
  have pred (a a' : Ω) (eq : p a = p a') (cz : z a = z a') :
      p (D a) = p (D a') := by
    funext i
    apply ((pt a i).bin_eq (pt a' i)).mpr
    suffices e : ⌊(b i).pt (a.1 i) + d i a.2⌋ = ⌊(b i).pt (a'.1 i) + d i a'.2⌋ by rw [e]
    have same : ⌊(b i).pt (a.1 i)⌋ = ⌊(b i).pt (a'.1 i)⌋ := by
      apply Int.cast_inj (α:=ℝ) |>.mp
      rw [Cell.floor_pt, Cell.floor_pt]
      exact congrArg (fun i : (b i).Bin => (i.val:ℝ)) (congrFun eq i)

    have zz := congrFun cz i
    unfold z carry at zz; rw [same] at zz
    exact sub_left_inj.mp zz

  have base : push D (0 ⊗ₑ y) = 0 ⊗ₑ y := by
    let σ := Gate.swap M b.noise.lab
    have hx := hy.control_self (σ.trans (D.trans σ.symm)) (fun _ => rfl)
    rw [anchor_zero, push_trans, push_swap, push_trans] at hx
    have k := congrArg (push σ) hx
    rwa [push_push_symm, push_swap] at k
  rw [pre_read, ← heat_at_zero _ _ ht, ← heat_comp_fst]
  refine (g.reading_displacement ht _ base p z pred).trans
    (metric_bound ht (Nat.cast_nonneg _) hh ?_)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (P.entropy_joint_le (fun i a => z a i)).trans (Finset.sum_le_sum fun i _ =>
    (P.entropy_int_le_pow _ (bound i)).trans (by gcongr; norm_num))


namespace Levels
variable (c : Levels b b')

abbrev room (M : Lab finiteKit) :=
  c.tile.prod ((b.noise.lab.prod M).prod c.offset)

/-- Padding coordinates. -/
def openGate (M : Lab finiteKit) :
    Gate (b'.noise.lab.prod M) (c.room M) where
  toEquiv := {
    toFun u := (c.t u.1, (c.k u.1, u.2), (c.e u.1).2.2)
    invFun v := (c.e.symm (v.2.1.1, v.1, v.2.2), v.2.1.2)
    left_inv u := Prod.ext (c.e.symm_apply_apply u.1) rfl
    right_inv v := by simp only [t, k, Gate.apply_symm_apply]; rfl
  }
  isMap' := trivial

def addPadding (H : Geo finiteKit) (T : ℝ) (M : Lab finiteKit) :
    Context H (b.noise.lab.prod M) (c.room M) :=
  (Context.right _ 0).trans (.left (anchor H _ T) _)

/-- Pad a box state, producing a state in finer coordinates. -/
def pad (H : Geo finiteKit) (T : ℝ) (M : Lab finiteKit) :
    Context H (b.noise.lab.prod M) (b'.noise.lab.prod M) :=
  (c.addPadding H T M).trans (.gate _ (c.openGate M).symm)

lemma pad_app (u : State H (b.noise.lab.prod M)) :
    (c.pad H T M).app u =
      push (c.openGate M).symm (anchor H _ T ⊗ₑ u ⊗ₑ 0) := rfl

variable {c} (a : c.Alignment ε)


def Alignment.rekey (M : Lab finiteKit) : Gate (c.room M) (c.room M) :=
  ((((Shift.reg b.noise).onFst M).onFst c.offset).fiberGate.pull ⟨a.s, trivial⟩).gate

def Alignment.context (H : Geo finiteKit) (T : ℝ) (M : Lab finiteKit) :
    Context H (b.noise.lab.prod M) (b'.noise.lab.prod M) :=
  (c.addPadding H T M).trans (.gate _ ((c.openGate M).trans (a.rekey M)).symm)

lemma Alignment.context_eq {u : State H (b.noise.lab.prod M)}
    (high : High ((Shift.reg b.noise).onFst M) u T) :
    (a.context H T M).app u = (c.pad H T M).app u := by
  let y := (c.addPadding H T M).app u
  have eq : push (a.rekey M) y = y :=
    (high.onFst _).control ⟨a.s, trivial⟩ le_rfl
  have eq' : push (a.rekey M).symm y = y := by
    exact (congrArg _ eq.symm).trans (push_symm_push ..)
  change push _ y = _
  rw [Gate.trans_symm, push_trans, eq']; rfl


private def shifted (H : Geo finiteKit) (b : Box ι) (s : M → b.Noise) :
    Context H b.noise.lab (b.noise.lab.prod M) :=
  (Context.right _ 0).trans (.gate _ (drift b.noise s))

private lemma shifted_high [Split H] (s : M → b.Noise) :
    High ((Shift.reg b.noise).onFst M)
      ((shifted H b s).app (b.thermal H T)) T := by
  rw [Box.thermal_eq]
  exact ((high_average ..).onFst _).push (drift b.noise s) _
    (fun _ _ => Prod.ext (add_right_comm ..) rfl)

private lemma vertex (s : M → b.Noise) (C : Lab finiteKit) (i : C → b.Noise) :
    ∃ p : Piece (C.prod (b.noise.lab.prod M)) (C.prod b.hot),
      (shifted H b s).lift C (orbit b.noise T (b.pre H T) C i) = readLine H p T ∧
      (∀ u, p u = (u.1, b.bin (u.2.1 - s u.2.2 - i u.1))) := by
  simp only [shifted, Context.trans, Context.gate, Context.right]
  rw [Box.pre_read, orbit_read, read_cold, read_gate, read_gate]
  refine ⟨_, rfl, fun u => Prod.ext rfl ?_⟩
  rw [Piece.pull_apply, Piece.pull_apply, Piece.comp_apply, reading_apply, Box.piece_apply]

  simp only [sub_eq_add_neg]; rfl

private lemma padded_vertex (s : M → b.Noise) (C : Lab finiteKit) (i : C → b.Noise) :
    ∃ p : Piece (C.prod (b'.noise.lab.prod M)) (c.tile.prod (C.prod b.hot)),
      (a.context H T M).lift C ((shifted H b s).lift C (orbit b.noise T (b.pre H T) C i)) =
        readLine H p T ∧
      (∀ u, p u = (c.t u.2.1, u.1, b.bin (a.piece u.2.1 - s u.2.2 - i u.1))) := by
  obtain ⟨q, hq, hv⟩ := vertex (H:=H) (T:=T) s C i
  simp only [hq, Alignment.context, addPadding, Context.trans, Context.left,
    Context.right, Context.gate]
  rw [read_cold, read_gate, ← readLine_all, ← readLine_prod, read_gate, read_gate]
  refine ⟨_, rfl, fun u => ?_⟩
  rw [Piece.pull_apply, Piece.pull_apply, Piece.prod_apply, Piece.pull_apply,
    Piece.comp_apply, hv]
  rfl


private lemma reverse_cost (fine : c.IsFine ε) (C : Lab finiteKit) :
    Real.log (Nat.card (c.tile.prod (C.prod b.hot))) - Real.log (Nat.card (C.prod b'.hot)) ≤
      Nat.card ι * (16 * ε) := by
  have e (A B : Lab finiteKit) : Real.log (Nat.card (A.prod B)) =
      Real.log (Nat.card A) + Real.log (Nat.card B) := by
    change Real.log (Nat.card (A × B)) = _
    rw [Nat.card_prod, Nat.cast_mul, Real.log_mul]
    all_goals exact_mod_cast Nat.card_pos.ne'
  rw [e, e, e]
  linear_combination fine.info

private lemma scalar (hp : 0 ≤ ε) (hle : ε ≤ 1) (hR : 2 ≤ R) :
    18 * (128 * ε * R) ^ (2 / 3 : ℝ) + 16 * ε ≤ 4096 * (ε * R) ^ (2 / 3 : ℝ) := by
  have s : ε ≤ (ε * R) ^ (2 / 3 : ℝ) :=
    calc
      _ ≤ ε ^ (2 / 3 : ℝ) := Real.self_le_rpow_of_le_one hp hle (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow hp (le_mul_of_one_le_right hp (by linarith)) (by norm_num)
  have hr : 0 ≤ ε * R := mul_nonneg hp (by linarith)
  rw [mul_assoc 128, Real.mul_rpow (by norm_num) hr]
  have k : (128:ℝ) ^ (2 / 3 : ℝ) ≤ 128 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  nlinarith


lemma transfer [ReadingComparisonResults]
    (g : Good H w) (ht : 0 ≤ T) (fine : c.IsFine ε)
    (hp : 0 ≤ ε) (hle : ε ≤ 1) (hR : 2 ≤ R)
    (s : M → b.Noise) (s' : M → b'.Noise)
    (step : ∀ m i, ∃ r : ℝ, |r| + 2 ≤ R ∧
      (b i).At (s m i) r ∧ (b' i).At (s' m i) r) :
    dist (push (drift b'.noise s') (b'.thermal H T ⊗ₑ 0))
      ((c.pad H T M).app (push (drift b.noise s) (b.thermal H T ⊗ₑ 0))) ≤
      128 * (Nat.card ι + 1) * (ε * R) ^ (1 / 3 : ℝ) * T * √w := by
  let := g.split
  obtain ⟨a⟩ := fine.align
  change dist ((shifted H b' s').app (b'.thermal H T))
    ((c.pad H T M).app ((shifted H b s).app (b.thermal H T))) ≤ _
  rw [← a.context_eq (shifted_high s), Box.thermal_eq, Box.thermal_eq]
  refine couple _ _ _ _ _ a.piece (shifted H b' s')
    ((shifted H b s).trans (a.context H T M)) ?_
  intro C f
  obtain ⟨p, e, hp'⟩ := vertex (H:=H) (T:=T) s' C f
  obtain ⟨q, d, hq⟩ := padded_vertex (H:=H) (T:=T) a s C (a.piece ∘ f)
  simp only [Context.trans, e, d]


  let d₁ := Nat.card ι * (18 * (128 * ε * R) ^ (2 / 3 : ℝ))
  let d₂ := Nat.card ι * (16 * ε)
  have h₁ : (unif _).condEntropy p q ≤ d₁ := by
    rw [funext hp']
    apply predict fine a hp hR s s' step f
    intro u v eq
    rw [hq, hq] at eq
    obtain ⟨h, e⟩ := Prod.mk.inj eq
    obtain ⟨k, r⟩ := Prod.mk.inj e
    exact ⟨k, h, r⟩
  have h₂ : (unif _).condEntropy q p ≤ d₁ + d₂ := by
    rw [flip_cond]
    exact add_le_add h₁ (reverse_cost fine C)
  rw [← heat_at_zero _ _ ht, ← heat_at_zero _ _ ht]
  refine (g.readings ht _ _ _ (le_add_of_le_of_nonneg h₁ (by unfold d₂; positivity)) h₂).trans
    (metric_bound ht (Nat.cast_nonneg _) (mul_nonneg hp (by linarith)) ?_)
  rw [show d₁ + d₂ = _ from (mul_add ..).symm]
  exact mul_le_mul_of_nonneg_left (scalar hp hle hR) (Nat.cast_nonneg _)

end Levels
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
