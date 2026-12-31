module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Slide

/-! Slips issued from static or moving roads. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

omit [Serre.Available] in
theorem Carry.lift {C : Type*} [Category* C] {x y z w X Y Z W : C}
    {f : x ⟶ y} {g : z ⟶ w} {h : X ⟶ Y} {k : Z ⟶ W}
    {a : x ≅ X} {b : y ≅ Y} {c : z ≅ Z} {d : w ≅ W}
    {i : x ≅ z} {j : y ≅ w} {I : X ≅ Z} {J : Y ≅ W}
    (s : Carry a b f h) (t : Carry c d g k) (u : Carry i I a.hom c.hom)
    (v : Carry j J b.hom d.hom) (e : Carry I J h k) :
    Carry i j f g := by
  rw [← u.determine, ← v.determine]
  exact s.trans (e.trans t.symm)

namespace Tube
variable {a : Tube l H M} {d : Bool} {m n : a.Manifest}
variable {p q : Batch M.N} {v w : Grain M.N} {x y : T → Qty}
variable {r : Recipe a.U a.lamps Z} {R S : Region M}

abbrev Slide.slip {s : Road p q} (h : a.Slide d m s v)
    (earn : Earn (a.collateral r x _) (a.collateral r y _) h.deck) :
    Slip (a.pier r d p v x) (a.pier r d q v y) :=
  ⟨_, h.raft, _, h.feed, earn⟩

abbrev Surf.slip {s : Tour (Shoot M) v w} (h : a.Surf d m p s)
    (earn : Earn (a.collateral r x _) (a.collateral r y _) h.deck) :
    Slip (a.pier r d p v x) (a.pier r d p w y) :=
  ⟨_, h.raft, _, h.feed, earn⟩

theorem Slide.haul {s : Road p q}
    (h : a.Slide d m s v) (k : a.Slide d n s w) (su : s.All fun f => f.Uses a.U R)
    {g : Shoot M v w} (gu : g.tape.Uses a.U S) (sep : Apart a.U R S) :
    Carry h.bill k.bill (a.stroke (haul p g)) (a.stroke (haul q g)) := by
  refine Carry.lift (h.pad.ends.1.along k.pad.ends.1 g)
    (h.pad.ends.2.along k.pad.ends.2 g) h.feed k.feed ?_
  exact h.along k su gu sep
theorem Surf.toll {s : Tour (Shoot M) v w}
    (h : a.Surf d m p s) (k : a.Surf d n q s)
    (su : s.All fun g => g.tape.Uses a.U S)
    {f : Tape M p q} (fu : f.Uses a.U R) (sep : Apart a.U R S) :
    Carry h.bill k.bill (a.stroke (toll f v)) (a.stroke (toll f w)) :=
  Carry.lift (h.pad.ends.1.across k.pad.ends.1 f) (h.pad.ends.2.across k.pad.ends.2 f)
    h.feed k.feed (h.across k su fu sep)

