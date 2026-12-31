module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Shuffling
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Batten
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Breeze

/-! Blowing kite-legs become hardy upon boarding a packet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine Tide

variable {s : PIT.Station I} {L : Lamps M}

structure Buoyant (s : PIT.Station I) (L : Lamps M) (x : Qty) {p q} (f : Tape M p q) : Prop where
  left : Swarm s x p
  right : Swarm s x q
  neutral : Tape.Neutral s L f
  hardy : Hardy s L f

variable {D : Type} [AddCommGroup D] {p : Sheet M.N D} {r : Roles I}
variable {a b : Stamp M} {z : Kite M a b}

def Winch (s : PIT.Station I) (L : Lamps M) (a b : Stamp M) {d e} (f : Tape M d e) :=
  ∀ x c, Draftable s x c → a.Fits s c → b.Fits s c →
    Swarm s x (d.mul c) ∧ Swarm s x (e.mul c) ∧ (f.wr c).Neutral s L

theorem blows (k : z.Blows s L) : z.Rig (Winch s L a b) :=
  ⟨fun x c h p q => (k x c h p q).1, fun x c h p q => (k x c h p q).2.1,
   fun x c h p q => (k x c h p q).2.2.1, fun x c h p q => (k x c h p q).2.2.2⟩

variable (pad : 0 ≤ s.pad) (ne : s.F.Nonempty) (g : ∀ i, (L i).Good)
variable (u : a.Lies s) (v : b.Lies s)
include pad ne g u v

theorem Winch.buoyant {d e} {f : Tape M d e} (h : Winch s L a b f)
    (k : PIT.Parcel M s r p) (wx : s.F.White p.tag.width)
    (pa : a.Fits s p.box) (pb : b.Fits s p.box) :
    Buoyant s L p.tag.width (f.wr p.box) := by
  have ⟨l,r,n⟩ := h _ _ (k.draftable pad wx) pa pb
  refine ⟨l,r,n, p.box.use, k.usage.spare.roleSpare, ?_⟩
  intro w Y y fresh E t
  have ⟨d,a⟩ := batten pad ne k wx y fresh t
  rw [Tape.neutral_assoc s L g]
  exact (h _ _ d (a _ u pa) (a _ v pb)).2.2

theorem gusting (k : z.Blows s L)
    {q : Sheet M.N D} (w : LoadPair M s p q)
    (white : s.F.White (p*q).tag.width)
    (pa : a.Fits s (p*q).box) (pb : b.Fits s (p*q).box) :
    z.Rig fun f => Buoyant s L (p*q).tag.width ((f.wr p.box).wr q.box) :=
  Kite.Rig.map (blows k) fun f h =>
    let e := Winch.buoyant pad ne g u v h w.prod white pa pb
    let d := Rib.band_assoc_left f p.box q.box
    ⟨swarm_back (Rib.assoc _ _ _) e.left, swarm_back (Rib.assoc _ _ _) e.right,
      (neutral_shuffle _ _ g d).mpr e.neutral, hardy_back _ _ g d e.hardy⟩

