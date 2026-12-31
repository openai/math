module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.CabCut

/-!
# The detector expression
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} [Compatible R] {H : Axes R} {l : Lens} {δ : ℝ}
variable {p : Picker H l δ} {s : Spin}


structure Focus (p : Picker H l δ) (s : Spin) where
  d : Sensor R s
  good : d.Good H l
  law {w : ℝ} : 0 < w → (H w).Law

omit [Compatible R] in
lemma Picker.yp (p : Picker H l δ) : 0 < p.y := l.pos.trans_le p.long

lemma Lens.f_pos (l : Lens) : 0 < l.f :=
  mul_pos (Nat.cast_pos.mpr ((by decide : 0 < 2).trans l.big)) l.pos

namespace Focus
variable (F : Focus p s)

abbrev Y : Reg R := ⟨_, (F.law p.yp).neutral, (F.law p.yp).rank.symm ▸ p.yp⟩
abbrev V : Reg R := ⟨_, (F.law l.f_pos).neutral, (F.law l.f_pos).rank.symm ▸ l.f_pos⟩
abbrev P := F.V ⊗ᵣ F.d.band
abbrev E := F.Y ⊗ᵣ F.P

lemma yr : F.Y.b.rank = p.y := (F.law p.yp).rank
lemma vr : F.V.b.rank = l.f := (F.law l.f_pos).rank
lemma pr : F.P.b.rank = l.f := by rw [P, Reg.rank_tensor, vr, F.good.rank, mul_one]
lemma er : F.E.b.rank = p.y * l.f := by rw [E, Reg.rank_tensor, yr, pr]

def jet (t : DyadRoot) : F.Y.Cut := (H p.y).pkt (.ofDyad t) l.h
def ker : F.Y.Cut := p.pass.ker
def spot (t : DyadRoot) : F.Y.Cut :=
  p.pass.pull ((H p.W).pkt (.ofDyad (t⁻¹ ^ p.m)) p.r)
def patch (t : Grid s) : F.P.Cut := ⊤ ⊗ₓ F.d.x t
def den : F.P.Cut := F.d.pool H l
def floorCut : F.E.Cut := (F.ker ⊗ₓ ⊤) ⊔ (⊤ ⊗ₓ F.den)

def row (t : Grid s) (S : Finset (Grid s)) (i : l.Row) : F.E.Cut :=
  S.sup (fun u => F.jet u.1 ⊗ₓ F.patch ((t*u) ^ Lens.step i))

def core (t : Grid s) (S : Finset (Grid s)) : F.E.Cut :=
  Finset.univ.inf (F.row t S)

def reading (t : Grid s) (S : Finset (Grid s)) : F.E.Cut :=
  F.core t S ⊔ F.floorCut

end Focus

namespace Picker
variable (p : Picker H l δ)

/-- Detected reserve, independent of the sensor/grid. -/
def reserve := gap ((H p.y).pkt idSite l.h) p.pass.ker * (l.f * l.gap / 4)

end Picker
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
