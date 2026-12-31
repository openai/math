module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Hook
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Promote
public import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# At a tie: vertical seam
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Dust Supply Emission PIT
open scoped Ac
open ArithmeticShtukas Ketch

variable {L : Type} [Field L] [NumberField L] {B : Backdrop} {S : FieldSetup L}
  {g : Foundry B S} {G H : WireSys B.N}

/-- Same ambient actor; two specializations which should agree through μ.
Signed pieces may be larger on the H side. -/
structure Awl (μ : G.Spec H) where
  y : Tailor H
  twist (v : y.a.View) : G.op.Spec (y.port v).sys

namespace Awl

variable {μ : G.Spec H} (k : Awl μ) (w : g.Shop)
  {I : Type} (U : UFrame I) (v : I → k.y.a.View)
  (m : ((B.script S G).theme I).Records)

abbrev x : Tailor G := { k.y with special := k.twist }

structure Tied : Prop where
  tie v : k.twist v = (k.y.special v).comp μ.op
  key₁ : k.x.Key w
  key₂ : k.y.Key w

abbrev source : Ketch.Deck g.costumer ((B.script S G).theme I) U where
  actor _ := k.x.actor w
  view := v
  recs := m

abbrev target : Ketch.Deck g.costumer ((B.script S H).theme I) U where
  actor _ := k.y.actor w
  view := v
  recs := Tender.promote μ m

def helix : Helix (k.source w U v m) (.id _) (k.target w U v m) where
  twist i := fixedTwist _ i

lemma helix_valid : (k.helix w U v m).Valid :=
  ⟨.of_forall fun i => fixedTwist_valid _ i, .of_forall fun _ => show _ = _ from rfl⟩

end Awl

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Emission

class AwlLaw : Prop where
  hooked [Serre.Available.{0}]
      {L : Type} [Field L] [NumberField L] {B : Backdrop} {S : FieldSetup L}
      {g : Foundry B S} {G H : WireSys B.N} {μ : G.Spec H}
      {k : Awl μ} {w : g.Shop} {I : Type} {U : UFrame I}
      {v : I → k.y.a.View} {m : ((B.script S G).theme I).Records}
      {s : ℕ → ℕ} {d : Deck U} {F : Face} (σ : Seal.Mode)
      (tie : k.Tied w)
      (src : (k.source w U v m).years.Age U (k.source w U v m).buttons s d F m)
      (tgt : (k.target w U v m).years.Age U (k.target w U v m).buttons
        s d F (Tender.promote μ m)) :
      (k.helix w U v m).Hooked σ F

end OAI.NumberTheory.Langlands.LatticeModifications
