module

public import OAI.NumberTheory.Langlands.Low.Door.Step
public import OAI.NumberTheory.Langlands.Cloud.Spree
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows

/-! # Specialization through doors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C C' : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  [Abel C'] [TauDepth C'] [Measured C'] [LocalCore C'] [SemTensor C'] [TailTensor C']
  [Subsingleton (Eval C')]
  {A B : Cloud} [A.Central] [B.Central]
  {F : TFun A.N (FB C)} {G : TFun B.N (FB C')}

/-- A rank-preserving specialization connecting two doors.
L and K phantom for ergonomic use. -/
structure Wash (L : Door A F) (K : Door B G) (T : TFun A.N B.N) where
  s : A.Spree B T.toAF
  one : s.scale = 1
  scalar : s.Scalar
  whisk (Y) : s.Whisk Y (T Y) (fun X => T.mul X Y)
  free {d X} {p : Sb (A.W.eval d X)} :
    A.R.SupportsSb ⊥ p → B.R.SupportsSb ⊥ (s.sp p)
  cover {d X} (p : Sb (A.W.eval d X)) :
    ∃ f : Mor (A.W.eval d X) (A.W.eval d X), f.range = p ∧ s.Covers d f

namespace Wash

variable {L : Door A F} {K : Door B G} {T : TFun A.N B.N}
  (W : Wash L K T) {c d : ℝ} {X Y : A.N} {hd : 0 < d}
  {u v : Sb (win d (F X))}

/-- Wash a recognized passive cut. -/
def wash (hd : 0 < d) (u : Sb (win d (F X))) : Sb (win d (G (T X))) :=
  K.back hd (W.s.sp (L.cut hd u))

lemma pair {p} (h : L.Pair hd u p) : K.Pair hd (W.wash hd u) (W.s.sp p) := by
  rw [wash,h.cut]
  exact K.pair_back hd (W.free h.free)

lemma on (hu : L.On hd u) : K.On hd (W.wash hd u) := (W.pair hu.pair).on

lemma size (hu : L.On hd u) : (len C').sb (W.wash hd u) = (len C).sb u := by
  rw [← K.size (W.pair hu.pair), W.s.len_sp, W.one, one_mul, L.size hu.pair]

lemma top (hd : 0 < d) (X) : W.wash hd (⊤ : Sb (win d (F X))) = ⊤ :=
  ((W.pair (L.top hd X)).eq (K.top hd _)).mp (W.s.sp_top d X)

lemma bot (hd : 0 < d) (X) : W.wash hd (⊥ : Sb (win d (F X))) = ⊥ :=
  ((W.pair (L.bot hd X)).eq (K.bot hd _)).mp (W.s.sp_bot d X)

lemma mono (hu : L.On hd u) (hv : L.On hd v) (h : u ≤ v) :
    W.wash hd u ≤ W.wash hd v :=
  ((W.pair hu.pair).le (W.pair hv.pair)).mp (W.s.mono ((hu.pair.le hv.pair).mpr h))

lemma gap_le (hu : L.On hd u) (hv : L.On hd v) :
    gap (W.wash hd u) (W.wash hd v) ≤ gap u v := by
  rw [gap, gap, Sb.rk_eq, Sb.rk_eq u, W.size hu]
  refine sub_le_sub_left ?_ _
  rw [Sb.rk_eq (u ⊓ v), ← W.size (hu.inf hv)]
  exact rk_mono (le_inf (W.mono (hu.inf hv) hu inf_le_left) (W.mono (hu.inf hv) hv inf_le_right))

lemma dist_le (hu : L.On hd u) (hv : L.On hd v) :
    dist (W.wash hd u) (W.wash hd v) ≤ dist u v :=
  add_le_add (W.gap_le hu hv) (W.gap_le hv hu)

lemma inc {y : Sb (win d (F Y))} (f : Mor X Y) (hu : L.On hd u) (hy : L.On hd y)
    (h : ((eval F d).map f).push u ≤ y) :
    ((eval G d).map (T.map f)).push (W.wash hd u) ≤ W.wash hd y :=
  ((K.push _ (W.pair hu.pair)).le (W.pair hy.pair)).mp
    (W.s.inc f (((L.push f hu.pair).le hy.pair).mpr h))

lemma cyl (hu : L.On hd u) (Y) :
    W.wash hd ((port F hd).cyl Y u) =
      ((eval G d).map (T.mul X Y).hom).push ((port G hd).cyl (T Y) (W.wash hd u)) :=
  ((W.pair (L.cyl Y hu.pair)).eq (K.push _ (K.cyl _ (W.pair hu.pair)))).mp (W.whisk Y _)

lemma down_pull (hu : L.On hd u) (le : d ≤ c) :
    W.wash (hd.trans_le le) ((down _ le).pull u) = (down _ le).pull (W.wash hd u) :=
  ((W.pair (L.down_pull le hu.pair)).eq (K.down_pull le (W.pair hu.pair))).mp (W.s.sp_pull_down le _)

lemma up_push (hu : L.On hd u) (le : d ≤ c) :
    W.wash (hd.trans_le le) ((up _ le).push u) = (up _ le).push (W.wash hd u) :=
  ((W.pair (L.up_push le hu.pair)).eq (K.up_push le (W.pair hu.pair))).mp
    (W.scalar.sp_push_up le _)

lemma down_push_le (hu : L.On hd u) (hc : 0 < c) (le : c ≤ d) :
    (down _ le).push (W.wash hd u) ≤ W.wash hc ((down _ le).push u) := by
  rw [Mor.push_le_iff, ← W.down_pull (hu.down_push hc le) le]
  exact W.mono hu ((hu.down_push hc le).down_pull le) (Mor.push_le_iff.mp le_rfl)

lemma le_up_pull (hu : L.On hd u) (hc : 0 < c) (le : c ≤ d) :
    W.wash hc ((up _ le).pull u) ≤ (up _ le).pull (W.wash hd u) := by
  rw [← Mor.push_le_iff, ← W.up_push (hu.up_pull hc le) le]
  exact W.mono ((hu.up_pull hc le).up_push le) hu (Mor.push_le_iff.mpr le_rfl)

end Wash
end OAI.NumberTheory.Langlands.Low.Door
