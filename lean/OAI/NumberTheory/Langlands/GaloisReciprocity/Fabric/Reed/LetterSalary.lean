module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.TrailDraw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Rust
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Tied
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral

/-!
# Scalar heights for all profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  (r s : Reed A) (c : Backdrop T) {X : B.R.N}

variable [c.Valid]

omit [House T] in
theorem salary (A : T.Atlas) [Loft A] {p : Profile c.sky.G}
    {w : ℝ} (hw : p.mass < w) (hx : (B.R.ofN X).rank = 1) :
    (c.seat A).ht (B.R.ofN X) w ((c.seat A).slot (B.R.ofN X) w p) =
      c.sky.energy p + ↑((w - p.mass) * p.moment : ℝ) := by
  have k := (B.R.neutral_ofN X).d_tRight ((c.seat A).t.T w) ((c.seat A).l.kernel w p)
  rw [hx,EReal.coe_one,one_mul] at k
  exact (congrArg Neg.neg k).trans (c.seat_height A p hw)

variable [r.Valid]

theorem painted_letter (p : Profile c.sky.G) (hx : (B.R.ofN X).rank = 1) :
    r.Painted (r.letter c p X) (inflate c.q p) p.moment
      (c.sky.energy p - ↑(p.mass * p.moment : ℝ)) := by
  intro w hw
  rw [mass_inflate] at hw
  rw [rust, ← (r.stroke_letter c p w X).height, salary c A hw hx,
    sub_mul,sub_eq_neg_add,EReal.coe_add,EReal.coe_neg, ← add_assoc]
  rfl

variable [s.Valid]

theorem dual_energy (ne : r.y ≠ s.y) (p : Profile c.sky.G) :
    c.sky.energy p = c.sky.energy p.dual := by
  let X := tUnit B.R.N
  have m : (duo T).mass X = 1 := WireSys.mass_unit _
  have k : (B.R.ofN X).rank = 1 := (Tower.ProductLaws.mass _ _).symm.trans m
  have l (r : Reed A) (p : Profile c.sky.G) : (r.letter c p X).colen = p.mass := by
    rw [letter,slot,Lines.colen_slot, ← WireSys.ArithModel.mass_bundle,m,mul_one,mass_inflate]
  have h := r.paired_slot s ⊤ (native c.q p) X
  rw [turn_inflate ne] at h
  change r.Paired s _ _ _ (r.letter c p X) (s.letter c p.dual X) at h
  have k : (c.sky.energy p : EReal) - ↑(p.mass * p.moment : ℝ) =
      c.sky.energy p.dual - ↑(p.dual.mass * p.dual.moment : ℝ) := by
    apply paint_eq ne h
    · rw [l,Profile.mass_dual]
      exact r.painted_letter c p k
    · rw [turn_inflate ne,l, ← p.moment_dual]
      exact s.painted_letter c p.dual k
  rw [Profile.mass_dual,Profile.moment_dual,mul_comm p.moment] at k
  have k := congrArg (· + (↑(p.mass * p.moment : ℝ) : EReal)) k
  rw [EReal.sub_add_cancel,EReal.sub_add_cancel] at k
  exact_mod_cast k

theorem dual_regular (ne : r.y ≠ s.y) (p : Profile c.sky.G)
    (hp : c.sky.Regular p) : c.sky.Regular p.dual :=
  ⟨hp.1.dual, by rw [← r.dual_energy s c ne]; exact hp.2⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
