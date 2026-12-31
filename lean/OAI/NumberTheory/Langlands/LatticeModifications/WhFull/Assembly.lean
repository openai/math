module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Beaten
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Spec
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Looking

/-!
# From shared evaluations to arbitrary full packets
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply FullTest Licence Pair.Illum
open scoped Ac

private lemma same_iff {C : Type} [Category.{0} C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Oriel.Same f g ↔ ∃ i : X ≅ Y, i.hom ≫ g = f :=
  exists_congr fun _ => eq_comm

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
         [Gear.Gels] [GoldworkLaw] (P : Bonus.Port K T)
         {p s d} (h : P.x.Age P.U p s d P.F P.m)
         (amber : ∀ {π}, (stock P π).Arsenal s →
           ∀ {j x}, (roll P π).live j x → Amber P false (stamp P j x.val))

variable (co : P.Concord s) (un : P.United s) (gl : P.Glider s)

include h amber co un

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

private theorem strict_relay
    {Y : Mint P.heart} (y : Y.Good 1)
    {π} (a : (stock P π).Arsenal s) {e : P.Extension} (c : e.Certified)
    {m : Seal.Mode} {z : P.Sibling m e} (l : Line P m Y) (w : P.Monitor s Y π z)
    (x : (stock P π).Packet) :
    ∃ q : Joint P π, Nonempty (Relay false (home l q.left) (wide w x)) := by
  obtain ⟨q, _, f, g⟩ := GoldworkLaw.bridge P h a x
  obtain ⟨r⟩ := relay_span (amber a) w f g
  let u := home l q.left
  -- Normalize raw endpoint, avoiding comparisons of
  -- sheet/rank via two different programs.
  let v := { wide w q.right with
    sheet := q.sheet
    rank := PIT.rank P.M P.U q.sheet.box
    live := fun j => P.bill.edict.head.Live (stamp P j q.sheet).tag }
  refine ⟨q, ⟨Relay.prepend (y := v) r u.gear u.live u.frame (fun _ t => t) ?_
    (un Y y π a m c z w l q)⟩⟩
  intro j t X k Z j' mono
  rw [Category.comp_id, same_iff, same_iff]
  exact co Y y π a m c z w l q j t k j' fun i e =>
    mono i _ (e.trans Limits.zero_comp.symm)

include gl

public theorem parley_of [PaintLawL] : Parley P s where
  strict := strict_relay P h amber co un
  loose {Y} y {π} a {_} c {m} {z} l w x := by
    obtain ⟨k, ⟨r⟩⟩ := relay_pad (PaintLawL.armed P h a) w x
    obtain ⟨w', good⟩ := gl Y y π a m c z w
    obtain ⟨i,g,p⟩ := good k
    let u := wide w' k
    let v := { wider w (Stock.wider k) with
      sheet := k.val
      rank := PIT.rank P.M P.U k.val.box }
    have a' : Nonempty (Relay true u (wider w x)) := by
      refine ⟨Relay.prepend (y := v) r u.gear u.live u.frame (fun _ t => t.1)
        ?_ (fun _ => ⟨i,g,fun j h => p j _ _⟩)⟩
      intro j t
      apply Saves.of_iso i
      rw [Category.comp_id]
      exact p j _ _
    obtain ⟨q, ⟨r'⟩⟩ := strict_relay P h amber co un y a c l w' k
    exact ⟨q, ⟨r'.inflate.trans a'.some⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
