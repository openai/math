module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Seam
public import OAI.NumberTheory.Langlands.Profile.Rectangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-!
# Validity of a seam via moving rectangles
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve

/-- To get controls and transversality, a single lsc profile of mass and
moment strictly bigger than the thickness suffices: we assume all its
rectangles constrain the diagonal. Note `f` is over the full tower,
not just the backdrop stage. -/
class RakeAPI : Prop where
  rake {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
      [T.Valid] [SecondCountableTopology T.K] (c : Backdrop T) [c.Valid]
      (A : T.Atlas) [A.Valid] [A.Unit] {d e : ℝ} (he : 0 < e) (h : e ≤ d)
      (M : (c.seat A).Seam d e) (hm : 0 < M.m)
      (hmass : M.B.mass = e - M.m) (hr : c.sky.Regular M.B)
      (hc : ((A.tape.T d).tensor (A.tape.T e)).Clear M.D)
      (f : Profile T.K) (hf : LowerSemicontinuous f)
      (hμ : M.m < f.mass) (hν : M.m < f.moment)
      (rect : ∀ H J, f.Rect J H →
        M.D ≤ (A.label.kernel d H).tensor ⊤ ⊔ Sb.tensor ⊤ (A.label.kernel e J)) :
    M.Valid

end OAI.NumberTheory.Langlands.GaloisReciprocity
