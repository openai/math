module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Twist
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Lining: interior coat lift of static flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (w : NNReal)

def liningMono (i) : RankMono (S.Cut i) (Skin c A b i w) where
  toFun d := L.coat s w ((field c b).st d)
  monotone := (L.coat_mono s w).comp ((field c b).stHom i).monotone
  map_top := by rw [Screen.st_top, coat_top]
  map_bot := by rw [Screen.st_bot, coat_bot]
  scale := w
  scale_nonneg := w.prop
  rk_apply d := by
    have h : (L.toll s).bill ((field c b).st d) ≤ ↑(0 : ℝ) := by
      rw [Fee.bill_st]
      change (↑(rk d * 0 : ℝ) : EReal) ≤ _
      rw [mul_zero]
    rw [← show rk ((field c b).st d) = rk d from rk_still c b d]
    exact le_antisymm (by simpa only [add_zero] using L.coat_upper s w h)
      (L.coat_lower s w _)

variable (z : S.Flag i)

def lining : Score2 (Skin c A b i w) :=
  (L.liningMono s w i).mapScore2 z

theorem lining_ge (t : ℝ) :
    (L.lining s w z).ge t = L.coat s w (((field c b).play z).ge t) := rfl

theorem lining_mean :
    (L.lining s w z).mean = w * ((field c b).play z).mean := by
  rw [Screen.mean_play, show (field c b).rank = 1 from rfl,one_mul]
  exact (L.liningMono s w i).mean_mapScore _

variable {z}

theorem lining_range {a b' : ℝ} (hz : z.InRange a b') :
    (L.lining s w z).InRange a b' :=
  let f := L.liningMono s w i
  ⟨(f.mapScore_constant _).symm.le.trans (f.monotone_mapScore hz.1),
    (f.monotone_mapScore hz.2).trans (f.mapScore_constant _).le⟩

theorem lining_invariant (g : i.Gate i) (hz : S.run g.port z = z) (t : ℝ) :
    twist c A b w g ((L.lining s w z).ge t) = (L.lining s w z).ge t := by
  rw [lining_ge, ← coat_gate, Screen.ge_play, ← Screen.st_push, ← Rack.ge_run,hz]

variable (z)

theorem lining_rad {v : NNReal} (h : v ≤ w) (p) (t : ℝ) :
    (c.seat A).rad _ p v w ((L.lining s w z).ge t) = (L.lining s v z).ge t :=
  L.coat_rad s h p _

theorem lining_clear (t : ℝ) :
    (c.seat A).ht _ w ((L.lining s w z).ge t) = 0 := by
  have h (x : Bool) : (T.const x).mem (crumb T b (z.ge t)) :=
    crumb_const T Braced.valid _ _
  rw [lining_ge]
  refine (L.coat_marked s w _).height.trans ?_
  rw [Screen.ge_play,raw_st,sec,
    (A.gammaLaws _ _).of_const (h _),T.d_eq_zero.mpr ((T.const _).lcyl _ (h _)),neg_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
