module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Radiant.Radiance
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Krill

/-! # Equally-yawed flares give flight-invariant readings -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {v : Viewer M} {B : Playbill M D ι} {P : Passage M D}

private theorem fleck_sub {a b : Batch M.N} {f g : MX M a b} {U : UFrame I}
    (k : Flare U v f g) : (f-g).Fleck U v.lamp := by
  filter_upwards [k] with i h
  intro j r s
  change (v.lamp i).eye.map (((f.val i j).at r s).arr - ((g.val i j).at r s).arr) = 0
  rw [Bench.Eye.map_sub, h j r s, sub_self]

theorem radiant_of_filters (a : P.Admits B.edict)
    (r : P.Reads B.reader B.edict.st B.edict.head)
    (h : B.edict.Basic)
    (e : B.edict.guard = Guard.any M)
    (t : P.Filters B.edict.st B.edict.head v.lamp) :
    Radiant v B := by
  intro p q f g x y l m k
  have u := t (f-g) x y l m (fleck_sub k)
  obtain ⟨u,z⟩ := r.kill x y u
  have v := a.growth _ _ g x y l (by unfold Heading.relax; rw [m, sub_self]; exact h.heading.zero)
    (by rw [e]; exact .of_forall fun _ _ _ _ => trivial)
  have w := (r.add x y u v).2
  rwa [sub_add_cancel, z, zero_add] at w

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
