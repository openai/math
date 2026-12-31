module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Feast
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Ring

/-!
# Bells on the yacht
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall
open Link
variable {R : Roster} {S : Shape R} {O : Layer S} {f : Fan S}
    (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)
    {J C I : Type} (D : Dialect J C S.Panel I)

local notation "Y" => w.yachtModel O h
local notation "X" => w.sailModel O h

def paint (v : Option S.Panel) : Cup.Stroke (Y).gd :=
  v.elim (w.U O h) (w.V O h)

def bell (u : ℝ) (v : Option S.Panel) : Walk Y → ℝ :=
  chank (paint w h v) (f.unitSlope / u) (2 * D.D)

def center (z : Walk Y) :=
  z.A.center ((w.yachtView O h).app z.x)

private def clang {k : Type} [CommRing k] {Z : Space k}
    (L : QC.Line Z) (s : L.sheaf.Sec) (v K : ℝ) (A : ValEnv k) (x : Z A.R) :=
  ringVal A v K ((QIdeal.Stamp.ofSec L s).ideal.val x)

private lemma clang_zero {k : Type} [CommRing k] {Z : Space k}
    (L : QC.Line Z) (s : L.sheaf.Sec)
    {v K : ℝ} (hv : 0 < v) (hK : 0 < K) (A : ValEnv k) (x : Z A.R) :
    clang L s v K A x = 0 ↔ A.center x ∉ s.zeroSet := by
  rw [QC.Sec.zeroSet_eq, Set.notMem_compl_iff, ← QIdeal.Stamp.good_ofSec L s,
    ValEnv.center, QIdeal.mem_good, clang]
  by_cases e : (QIdeal.Stamp.ofSec L s).ideal.val x = ⊤
  · rw [e, ringVal_top _ hK]
    exact iff_of_true rfl (fun g => (IsLocalRing.closedPoint _).isPrime.ne_top (top_unique g))
  · exact iff_of_false
      (ringVal_pos _ hv hK _ ((QIdeal.Stamp.ofSec L s).fg x) e).ne'
      (not_not.mpr (IsLocalRing.le_maximalIdeal e))

variable {u : ℝ} (pos : 0 < u) (dep : 0 < D.D)
include pos dep

lemma bell_U (z : Walk Y) :
    bell w h D u none z = 0 ↔ center w h z ∉ f.yachtU.zeroSet :=
  clang_zero f.yachtLine f.yachtU (div_pos f.unitSlope_pos pos)
    (show 0 < 2 * D.D from by positivity) z.A ((w.yachtView O h).app z.x)

lemma bell_V (z : Walk Y) (j : S.Panel) :
    bell w h D u (some j) z = 0 ↔ center w h z ∉ (w.jib.V j).zeroSet :=
  clang_zero (f.yachtEdge j) (w.jib.V j) (div_pos f.unitSlope_pos pos)
    (show 0 < 2 * D.D from by positivity) z.A ((w.yachtView O h).app z.x)

lemma bell_nn (z : Walk Y) (v) : 0 ≤ bell w h D u v z :=
  ringVal_nn _ (div_pos f.unitSlope_pos pos) (show 0 < 2 * D.D from by positivity) _

lemma bell_unit (z : Walk Y) : ∃ v, bell w h D u v z = 0 := by
  by_cases hu : center w h z ∈ f.yachtU.zeroSet
  · obtain ⟨j,hj⟩ := w.jib.cover hu
    exact ⟨_, (bell_V w h D pos dep z j).mpr hj⟩
  · exact ⟨_, (bell_U w h D pos dep z).mpr hu⟩

lemma read_U (z : Walk Y) (y : f.yachtOpen.space z.A.R)
    (e : (w.yachtView O h).app z.x = f.yachtOpen.ι.app y) :
    bell w h D u none z = 0 := by
  rw [bell_U w h D pos dep, center, e]
  exact y.property _

omit pos dep in
private lemma V_val (A : ValEnv R.k) (y : f.yachtOpen.space A.R) (j : S.Panel)
    (b : ((f.yachtEll j).pull f.yachtOpen.ι).Frame y) :
    (QIdeal.Stamp.ofSec (f.yachtEdge j) (w.jib.V j)).ideal.val (f.yachtOpen.ι.app y) =
      Ideal.span {b.coeff ((w.jib.v j).eval y) ^ (f.w.mult j : ℕ)} := by
  obtain ⟨d⟩ := QC.Line.Frame.nonempty (f.yachtLine.pull f.yachtOpen.ι) y
  have top : (QIdeal.Stamp.ofSec f.yachtLine f.yachtU).ideal.val (f.yachtOpen.ι.app y) = ⊤ := by
    rw [QIdeal.val_eq_top, QIdeal.Stamp.good_ofSec]
    intro p
    have v := y.property p
    rw [QC.Sec.zeroSet_eq, compl_compl] at v
    exact v
  have unit : IsUnit (d.coeff ((f.yachtU.pull f.yachtOpen.ι).eval y)) :=
    Ideal.span_singleton_eq_top.mp ((QIdeal.Stamp.val_ofSec _ _ d).symm.trans top)
  let L := (((f.yachtEll j).pull f.yachtOpen.ι).pow (f.w.mult j)).mul
    (f.yachtLine.pull f.yachtOpen.ι)
  have pv := w.jib.power j
  refine (congrArg (fun s => (QIdeal.Stamp.ofSec L s).ideal.val y) pv).trans ?_
  refine (QIdeal.Stamp.val_ofSec _ _ ((b.pow _).mul d)).trans ?_
  erw [QC.Sec.eval_tensor, QC.Line.Frame.coeff_mul, QC.Line.Frame.coeff_powSec,
    Ideal.span_singleton_mul_right_unit unit]

omit pos dep in
lemma read_V (z : Walk Y) (y : f.yachtOpen.space z.A.R)
    (e : (w.yachtView O h).app z.x = f.yachtOpen.ι.app y) (j : S.Panel)
    (b : ((f.yachtEll j).pull f.yachtOpen.ι).Frame y)
    (nz : b.coeff ((w.jib.v j).eval y) ≠ 0) :
    bell w h D u (some j) z =
      min (2 * D.D) (z.A.val (z.A.ι (b.coeff ((w.jib.v j).eval y))) / f.speed j / u) := by
  change clang (f.yachtEdge j) (w.jib.V j) (f.unitSlope/u) (2 * D.D)
    z.A ((w.yachtView O h).app z.x) = _
  rw [e, clang, V_val w _ _ _ b, ringVal_span _ (pow_ne_zero _ nz), value_pow _ _ nz]
  congr 1
  rw [← Fan.Wrap.aperture_ratio]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
