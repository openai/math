module

public import OAI.NumberTheory.Langlands.Shows

/-!
# Scalar horizontal action

Assemble across widths using the display criterion; compute
the image of any profile under Teichmüller scalars.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open ArithmeticGeometry.Langlands

open EN WeightMonodromy.MT Analysis.Langlands.Square Arrows.Scene.Windows Filter
open scoped Ac

variable {p : ℕ} [Fact p.Prime]

public theorem depth_root (x : unitBall (Tilt p (Cp p))) {d}
    (hd : Depth p x d) (j : ℕ) :
    Depth p (root p j x) (d / (p:ℝ)^j) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have eq : ‖root p j x‖ ^ (p^j) = ‖x‖ := by
    rw [← norm_pow, root_pow, sub_self, root_zero]
    exact Tilt.norm_sharp x.val
  apply pow_left_inj₀ (norm_nonneg _) (pRad_pos _ _).le (n := p^j) (by positivity) |>.mp
  rw [eq, hd.norm_eq, pRad, pRad, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    Nat.cast_pow, neg_mul, div_mul_cancel₀ _ (by positivity)]

public theorem shiftTo_spend (m : Mode) (p : ℕ) [Fact p.Prime] (j : ℕ) (d : ℝ) (f : Image) :
    shiftTo p j (spend m p d f) =
      spend m p (d / (p:ℝ)^j) (shiftTo p j f) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold shiftTo spend
  cases m
  · simp only [Int.cast_natCast, slide_fade, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp),
      div_mul_eq_mul_div]
  · simp only [div_eq_zero_iff, (show (p:ℝ)^j ≠ 0 by positivity), or_false]
    split <;> rfl

variable [Env] {B : Bank} [B.Radial] {m : Mode}
variable (O : Optic B p m) [O.Radial]

local notation "S" => B.geo.socket

public theorem teich_zact (l : ℕ) {s h f} (hf : Valid p s h f)
    (x : unitBall (Tilt p (Cp p))) {d} (hd : Depth p x d) :
    (zact O s l h (WittVector.teichmuller p x)).push (zval O l h f) =
      zval O l h (spend m p d f) := by
  have h0 : 0 ≤ d := hd.deep_iff.mp (deep_zero_iff.mpr x.2)
  have hg : Valid p s h (spend m p d f) := hf.spend h0
  obtain ⟨j,hj,gj⟩ := (tendsto_natCast_atTop_atTop.eventually
    ((hf.ready m l).and (hg.ready m l))).exists
  obtain ⟨A,hA⟩ := (mem_eventually (Ball.proj p 1 (root p j x))).exists
  obtain ⟨a,ha⟩ := (A.mem_iff _).mp hA
  rw [push_zact O hf hj (Entry.teich x a ha.symm l),
      spend_aux O (hj.fit A) (hf.shifted _) a _ _ ha.symm (depth_root x hd j),
      ← shiftTo_spend, read_zval O hg gj]

variable (s : ℝ) (l : ℕ)

private theorem compatible (x : AinfC p) :
    (S).W.Horizontal (X := ((S).wireFor (Z p l)).row) (Y := ((S).wireFor (Z p l)).row)
      (fun h => zact O s l h x) := by
  intro a b t st
  have fa := valid_flat p s a
  have fb := valid_flat p s b
  have fc := fa.peel st
  obtain ⟨j,ha,hb,hc⟩ :=
    ((fa.ready m l).and ((fb.ready m l).and (fc.ready m l))).exists
  obtain ⟨A,u,hu⟩ := (entry_eventually l x j).exists
  refine Displays.cross (S).W ((S).castMap (scalar A l).toAddMonoidHom)
    ((S).castMap (AddMonoidHom.mulLeft u)) st (shows_flat O ha hu) (shows_flat O hb hu)
    (read_flat O ha A) (read_flat O hb A) ?_
  rw [← (S).W.drop_le st, drop_aux O st (ha.fit A) (fa.shifted j)]
  exact aux_mono O (hc.fit A) (hb.fit A) (fb.shifted j) (slide_mono _ fc.le_flat)

private def op (x : AinfC p) : Mor ((S).cell (Z p l)) ((S).cell (Z p l)) :=
  (S).W.mkMor _ (compatible O s l x)

private theorem eval_op (h : ℝ) (x) :
    ((S).W.eval h).map (op O s l x) = zact O s l h x :=
  (S).W.eval_map_mkMor _ (compatible O s l x) h

/-- Horizontal scalar action. -/
public def zring : AinfC p →+* Mor ((S).cell (Z p l)) ((S).cell (Z p l)) where
  toFun := op O s l
  map_one' := (S).W.mor_ext fun h => by rw [eval_op, zact_one, Mor.one_def, AF.map_aid]
  map_zero' := (S).W.mor_ext fun h => by rw [eval_op, zact_zero, AF.map_zero]
  map_add' _ _ := (S).W.mor_ext fun h => by
    rw [eval_op, zact_add, AF.map_add, eval_op, eval_op]
  map_mul' _ _ := (S).W.mor_ext fun h => by
    rw [eval_op, zact_mul, Mor.mul_def, AF.map_seq, eval_op, eval_op]

public theorem eval_zring (h : ℝ) (x) :
    ((S).W.eval h).map (zring O s l x) = zact O s l h x :=
  eval_op O s l h x

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
