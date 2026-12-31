module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.AnnualPrep
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Gate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Sanctuary
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.LitProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.StraightProof

/-!
# Installing the chamber city.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Ordnance Lab Mint WT

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {E : A.Edition σ}

variable [ScanAPI R]

section

variable (b : A.Body)

include b

private lemma ready (d : Dial S σ)
    {a q} (h : Eon.Valid q S a) (le : A.floor ≤ q.l)
    (i : R.I) (α : Type) [Finite α] :
    (homeStreet A d h i α).Ready where
  reed := h.reed_valid i α
  nonempty := ⟨b.basic (holds h le i α)⟩
  ok _ := trivial
  has _ _ _ := ⟨_,rfl⟩

private lemma ready_all (d : Dial S σ)
    (i : R.I) (a : ℕ) {l : ℕ} (le : A.floor ≤ l) (α : Type) [Finite α] :
    (home A d i a l α).cabinet.Ready := by
  apply Annual.ready
  · exact fun y => ready b d y.2.1 (le.trans y.2.2) i α
  · exact fun _ _ _ _ _ => ⟨_,rfl⟩
  · intro _ _ _ _ _ _ t
    exact t.glint.transform

private lemma gates
    {d : Dial S σ} (v : d.Valid)
    (i : R.I) (a : ℕ) {l : ℕ} (le : A.floor ≤ l) (bright : S.Bright l)
    (α : Type) [Finite α] :
    (homeCity A d i a l α).Gates := by
  intro y
  have m := holds y.2.1 (le.trans y.2.2) i α
  exact chamber_gate b v m (bright.2 m.valid y.2.2)

end

theorem homeAPI [Subsingleton R.I] [GlowAPI R]
    [TempleReel R] [GD.TempleAPI R.k]
    [R.Valid] [PlateauAPI R] [BlinkLaw R] :
    HomeAPI R where
  scan := inferInstance
  blink := inferInstance
  plateau := inferInstance
  post := by
    intro _ _ _ _ d b v _ _ h le i α _
    exact Street.post_valid b (chamber_valid b v) (ready b d h le i α)
  city := by
    intro _ _ _ _ d b v i a _ le bright α _
    have r := ready_all b d i a le α
    have w := chamber_valid b v
    refine ⟨Annual.wealthy _ b bright r ?_ w, gates b v i a le bright α, Annual.lit_valid b _ w r⟩
    intro _ _ _ hy
    exact hy
  straight := by
    intro _ _ _ _ _ _ _ b v _ into _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu sub
    exact (home_walkway b v into hu sub).rails.permits

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
