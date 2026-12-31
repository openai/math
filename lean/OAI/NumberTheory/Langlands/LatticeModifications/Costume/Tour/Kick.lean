module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket

/-!
# Reissue a rotor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume.Tour

open scoped Ac
open Supply PIT Emission Filter

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
  {x : Costume E S} {v : x.View}
  {y : Yearly E T} {w : ∀ i, (y i).View}
  {g : x.Tour v y w} {U : UFrame I}
variable [Serre.Available.{0}] {a : S.Record} {b : T.Records}
  {φ : Foot ((x.year v).rod a) U ((y.years w).rod b)}

lemma kick {A : Tokens} {X} {f : Mor (x.wire X) ((x.gear a).v (deg A))}
    {f' : ∀ i, Mor ((y i).wire X) (((y i).gear (b i)).v (deg A))}
    (h : φ.lens.Pas (φ.src.cross X) (φ.grade.v (deg A)) f f') (z : Spigot X) :
    φ.grade.MoverRel ((z.map x.wire.toSTFun).post f)
      (fun i => (z.map (y i).wire.toSTFun).post (f' i)) :=
  ⟨φ.src.cross z.carrier, ((φ.src.map z.val).seq (φ.src.mul X z.carrier).inv).seq (h.wr _)⟩

omit [Serre.Available.{0}] in
private lemma again (D) {A : Tokens} (p : A.Plain) (z : Spigot (E.currency D A))
    (r : z.Rotor E.rank) (t : D = a.tray) :
    x.mint a A ((z.map x.wire.toSTFun).post (x.billAt a D A)) := by
  subst D
  rw [billAt_self]
  exact ⟨p,z,r,rfl⟩

lemma Ticket.replicates (h : g.Ticket φ) :
    φ.grade.Replicates a.tray.kit.tokens (x.mint a) (fun i => (y i).mint (b i)) := by
  rintro A t _ ⟨p,z,r,rfl⟩
  exact ⟨_, kick (h.bill t p) z, h.admits.reaches.mono fun i e => again _ p z r e.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Costume.Tour
