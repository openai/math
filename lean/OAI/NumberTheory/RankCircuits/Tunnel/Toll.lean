/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Subway
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.View g} {W : D.View g}

namespace Bar
variable {b : Bar V W} {X : V.carrier.Flag}
variable {x x' : V.Pt} {y y' : W.Pt} {c d : g.R}

theorem couples (k : b.Good) (i : V.carrier.Aut) (j : W.carrier.Aut)
    (natural : ∀ X, b.send.map (i.move X) = j.move (b.send.map X))
    (cost : ∀ {X}, X.Fits g → b.charge (i.move X) =ₐ[G.res g.v] b.charge X) :
    (b.track k).Couples (V.act i) (W.act j) := by
  intro x y c
  change b.Ticket _ _ _ ↔ b.Ticket _ _ _
  constructor
  · rintro ⟨X,p,q,h⟩
    obtain ⟨X,rfl⟩ : ∃ Z, X = i.move Z := ⟨_,(Iso.move_move_inv ..).symm⟩
    rw [natural] at q
    have p' : V.Projects X x := by simpa using p.act i⁻¹
    exact ⟨_,p',by simpa using q.act j⁻¹,by rtrop [k.gap,cost p'.fits]⟩
  · rintro ⟨X,p,q,h⟩
    exact ⟨_,p.act i,by rw [natural]; exact q.act j,by rtrop [k.gap,cost p.fits]⟩

theorem cost_of (i : V.carrier.Aut)
    (free : ∀ u, b.fee (i.image u) =ₐ[G.res g.v] b.fee u) (h : X.Fits g) :
    b.charge (i.move X) =ₐ[G.res g.v] b.charge X := by
  unfold charge; rw [i.lift_move X b.fee]; layer t
  by_cases m : g.Mod t
  · right; refine ⟨?_,by rtrop [V.le]⟩
    trop only [free (X.cut t),free ((0 : V.carrier.Flag).cut t)]
  · left; rw [distant h m]; simp

end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
