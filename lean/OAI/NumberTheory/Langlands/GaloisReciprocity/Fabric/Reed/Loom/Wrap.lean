module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Resize
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.CloakLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Lining
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.LiningCost

/-!
# Cloak and lining
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (x : L.Cut X i) (z : S.Flag i) (w : NNReal)

def wrap (M : ℝ) : Score2 (Skin c A b i w) :=
  resize X.mass M (L.cloak x w) + L.lining X.side.flip w z

def wrapped (M : ℝ) : (field c b).Flag i :=
  resize X.mass M (L.flash x) + (field c b).play z

variable {M N ε : ℝ} (hx : X.Active) (hm : 0 ≤ M)
include hx hm

theorem wrap_range (hz : z.InRange (-N) N) :
    (L.wrap x z w M).InRange (-(M+N)) (M+N) := by
  rw [neg_add]
  exact (resize_range hx.pos hm _ (L.cloak_range x w)).add (L.lining_range _ w hz)

theorem wrap_mean (hw : X.otherMass < w) (he : L.base.fuel x ≤ ε) :
    (L.wrap x z w M).mean ≤ w * (L.wrapped x z M).mean + 2 * M * ε / X.mass := by
  rw [wrap,wrapped,mean_sum,mean_sum,resize_mean hx.pos hm,resize_mean hx.pos hm,
    lining_mean,L.skin_rank,(field c b).rk_top,show (field c b).rank = 1 from rfl]
  have h := mul_le_mul_of_nonneg_left (L.cloak_mean x w hx.reg hw he)
    (div_nonneg (by positivity : 0 ≤ 2*M) X.mass_nonneg)
  refine le_trans (add_le_add (add_le_add h le_rfl) le_rfl) ?_
  exact le_of_eq (by ring)

theorem wrap_coat (hw : X.otherMass < w) :
    Dom (L.coat X.side.flip w) (L.wrapped x z M) (L.wrap x z w M) :=
  ((L.cloak_coat x w (X.otherMass_nonneg.trans_lt hw)).resize hx.pos hm
    (L.coat_bot ..)).add (fun t => (L.lining_ge _ w z t).ge)
      (L.coat_mono ..) (L.coat_span _ w)

theorem wrap_cost (hz : z.InRange (-N) N) (hw : X.otherMass < w) (he : L.base.fuel x ≤ ε) :
    liningCost (L.wrap x z w M) ≤ ENNReal.ofReal (2*M*(ε+w*X.mass)) := by
  have n := skin_neutral (c := c) (A := A) (b := b) w i
  have g := L.cloak_range x w
  have k := resize_range hx.pos hm _ g
  rw [show 2*M = M - -M by ring]
  refine (lining_free n k.bounded (L.lining_range _ w hz).bounded
    (L.lining_clear _ w z)).trans (lining_cap n (by linarith) k (fun t => ?_))
  obtain ⟨u,q⟩ := resize_cut hx.pos hm _ g t
  rw [q]
  exact L.cloak_cost x w hx.reg hw he u

theorem wrap_twist (g : i.Gate i) (h : (L.base.slot X).push g.port x = x)
    (hz : S.run g.port z = z) :
    Fixes (twist c A b w g) (L.wrap x z w M) :=
  ((L.cloak_gate x w g h).resize hx.pos hm).add (L.lining_invariant _ w g hz)

theorem wrap_rad (p) {v : NNReal} (h : v ≤ w) :
    Dom ((c.seat A).rad _ p v w) (L.wrap x z w M) (L.wrap x z v M) := by
  have gc := ((c.seat A).radixG (b.r.tile i) p v w).gc.dual
  exact ((L.cloak_rad x w p h).resize hx.pos hm (skinRad_bot ..)).add
    (fun t => (L.lining_rad _ w z h p t).le)
    gc.monotone_l (fun _ => gc.l_iSup)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
