/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VLFee
public import OAI.NumberTheory.RankCircuits.Lens.RadialShare
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


variable {z : Station} {s t : Slot} {p : HPrime} {θ : ℝˢ}
variable {X : z.C.Obj} {Y : z.H.Obj}
variable {P : RadialView X} {v : z.mat → X ⟶ₕ X} {R : X.Sub → Y.Sub}
variable {E : RadialView Y} {f : ℕˢ → Y ⟶ₕ Y}

namespace VLModel
variable {g : Scale} {x c : ℝˢ} {U : X.Sub} {i : ℕˢ}
variable (h : VLModel z s p θ P v R E f)
include h

private theorem fee_hyp (gd : g ≤ z.d) (tm : g.Mod θ) (cm : g.Mod c)
    (fare : z.fare p i =ₐ[z.G.v] c)
    (um : g.Mod U.dim.val) (st : ScalarStableFor z v g U)
    (ax : s.a ≤ x) (xb : x ≤ s.b) :
    c * (x * (P.hl' s U).val) ≤ₐ[g.v] x * ((R U).leak (f i).range).val ∧
    x * ((R U).leak (f i).range).val ≤ₐ[g.v] c * (x * (P.hl s U).val) := by
  have fm : g.Mod (z.fare p i) := by trop only [cm,gd,fare]
  have xm : z.G.Mod x := by trop only [ax,xb,h.live,s.b_le]
  have sx : g.Mod (z.G.res x * s.hrate z.G).val := by
    rtrop only [gd,ax,xb,h.live,s.b_le]
  have x0 : 0 ≤ z.G.res x := by rtrop only [xm,ax]
  obtain ⟨l,r⟩ := h.fee_sharp_scaled gd x0 sx tm fm um (st.pow fm)
  have drop {a b : ℝˢ} (e : a =ₐ[z.G.v] b) : a =ₐ[g.v] b := by trop only [e,gd]
  have gG : g ≤ z.G := by trop only [gd]
  have xe := Scale.res_approx xm
  have ce := fare.symm.trans (Scale.res_approx (fm.mono gG))
  have e (y : z.G.R) : c * (x * y.val) =ₐ[g.v]
      (z.G.res x * (z.G.res (z.fare p i) * y)).val := by
    rw [mul_left_comm,← mul_assoc,← mul_assoc]
    exact drop ((xe.mul ce xm (cm.mono gG)).mul_right y.mod)
  have e' (y : z.G.R) : x * y.val =ₐ[g.v] (z.G.res x * y).val := drop (xe.mul_right y.mod)
  exact ⟨(e _).le.trans (l.trans (e' _).symm.le),(e' _).le.trans (r.trans (e _).symm.le)⟩

/-- On a radial subslot, sharp endpoint bounds after scaling both sides by
frequency. Neither frequency nor its reciprocal need be moderate through g. -/
theorem fee_range (gd : g ≤ z.d) (tm : g.Mod θ)
    (cm : g.Mod c) (c0 : 0 ≤ c)
    (fare : z.fare p i =ₐ[z.G.v] c)
    (r : t.RadSub s) (u : U ≤ (P.slice t.a t.b).range)
    (um : g.Mod U.dim.val) (st : ScalarStableFor z v g U) :
    c * U.dim.val ≤ₐ[g.v] t.b * ((R U).leak (f i).range).val ∧
    t.a * ((R U).leak (f i).range).val ≤ₐ[g.v] c * U.dim.val := by
  obtain ⟨l,h'⟩ := h.cold.hl_endpoints h.live.warm r u (um.mono gd)
  have lo := (h.fee_hyp gd tm cm fare um st (r.cell.1.trans t.lt.le) r.cell.2.2).1
  have hi := (h.fee_hyp gd tm cm fare um st r.cell.1 (t.lt.le.trans r.cell.2.2)).2
  have mul {a b : ℝˢ} (e : a ≤ₐ[z.d.v] b) : c * a ≤ₐ[g.v] c * b := by
    have e' : a ≤ₐ[g.v] b := by trop only [gd,e]
    exact e'.mul_left_nonneg c0 cm
  exact ⟨(mul l).trans lo,hi.trans (mul h')⟩

end VLModel
end OAI.NumberTheory.RankCircuits.Square
