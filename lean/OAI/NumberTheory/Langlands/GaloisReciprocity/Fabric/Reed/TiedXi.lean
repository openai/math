module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Tied
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Rust
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Xi symmetry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  (r s : Reed A) (c : Backdrop T) {X : B.R.N}

theorem ht_nib (j : Bool) {w : NNReal} (a : Vial A w X) :
    (c.seat A).ht (B.R.ofN X) w (nib c A a) = -T.d j (T.axis j a) := by
  rw [Tower.ProductLaws.d_axis]
  rfl

variable [r.Valid]

theorem ht_quill (w : NNReal) {x : r.Pan X} (hx : r.Woven x) :
    (c.seat A).ht (B.R.ofN X) w (r.quill c x w) = r.rust x w := by
  rw [quill_nonneg,ht_nib c r.x,r.axis_load w hx]; rfl

variable {r s c} [c.Valid] {G : (duo T).Sub} {p : Profile c.sky.G}
  {x : r.Pan X} {y : s.Pan X} {u v : Script c A X}

theorem Trail.mass (hx : r.Trail c p x u) : ((c.seat A).occ _ p u).mass = x.colen :=
  (Side.low.mass_congr hx.occ_eq).trans
    (r.mass_occ c (facts c A).toReadLaw hx.fits)

variable [s.Valid]

theorem Tied.painted (h : r.Tied s c G p x y u v) (hp : c.sky.Regular p) :
    r.Painted x (inflate c.q p) y.colen ((c.seat A).xi _ p u) := by
  intro w hw
  rw [mass_inflate] at hw
  rw [← ht_quill r c w h.left.fits.woven, ← h.left.eq hw,
    (facts c A).affine _ (B.R.neutral_ofN X) hp h.left.normal.read hw,
    ← h.dual_mass, h.right.mass]

theorem Tied.xi (h : r.Tied s c G p x y u v)
    (hp : c.sky.Regular p) (hd : c.sky.Regular p.dual) :
    (c.seat A).xi _ p.dual v = (c.seat A).xi _ p u :=
  (paint_eq h.ne h.paired (h.painted hp) (by rw [turn_inflate h.ne]; exact h.symm.painted hd)).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
