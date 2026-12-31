module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Riff

/-!
# Wells and looms on an approved epoch

Synchronized API combining both services, for saturation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG

variable {R : Roster} {S : Shape R}
variable {A : Ordnance S}

/-- Album at physical roof. -/
abbrev Birch.album (p : Birch A) (e : A.Epoch) (μ : Set A.D.D → ℝ) : Album A where
  crop := e.ledger.crop
  μ := μ
  tells := p.tells
  roof := A.ceiling

namespace Birch

structure Piano (p : Birch A) (e : A.Epoch) (μ : Set A.D.D → ℝ)
    (a : Aperture S) : Prop
    extends p.Sells e μ a, A.Klavier where
  detailed (X : A.Rig) : (e.ledger.crop X).Detailed
  perform {X : A.Rig}
      {B I : Type} [Finite B] [Nonempty B] [LinearOrder I] [Finite I]
      {l : Lace X.farm.special.gd B I} (h : l.Valid) :
    ∃ w : Bean X.Fingers B I, w.Inspects l ∧ w.F.r = S.dim ∧
      ∀ ⦃w₀⦄, S.ValidWidth w₀ →
        ∃ r : Riff X, r.Works (p.album e μ) w l.horiz (X.farm.hrz w₀)
  slower {X : A.Rig} {d f b c} :
    p.tells X d b → p.tells X f c → b.y = c.y → b.U = c.U →
      b.cap ≤ c.cap → c.w ≤ b.w → ∀ z : X.Fingers, z.eval d ≤ z.eval f

end Birch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
variable {R : Roster} {S : Shape R}

def Ties (r : Reservoir) (a : Aperture S) : Prop :=
  ∀ ⦃A : Ordnance S⦄, A.Tuned →
    ∀ ⦃ν e⦄, r.accept (A := A) ν e →
      ∀ ⦃μ⦄, Setting.Trace.Amounts ν μ → ∃ p : A.Birch, p.Piano e μ a

def Resounding (r : Reservoir) : Prop :=
  ∀ {R : Roster} (S : Shape R), ∃ a : Aperture S, r.Ties a

lemma Ties.stocks {r : Reservoir} {a : Aperture S} (h : r.Ties a) :
    r.Stocks a := by
  intro A t ν e ac μ am
  obtain ⟨p,v⟩ := h t ac am
  exact ⟨p,v.toSells⟩

lemma Resounding.stocked {r : Reservoir} (h : r.Resounding) : r.Stocked := by
  intro R S
  obtain ⟨a,v⟩ := h S
  exact ⟨a,v.stocks⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
