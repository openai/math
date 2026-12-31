module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vent

/-!
# The reading equation

At the summit, the vent tells the value of every vertical fee
(at each model of the bunker), in a high enough season for an
actual pair with gateway, and using any joint label for that pair.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}

lemma Spire.Gateway.exists_marks {x : s.Pair}
    (h : s.Gateway Ω x.1 x.2) :
    ∃ d : l.Imprint Ω, s.Marks d x := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨⟨fun _ => x.1.label,fun _ => g,hg⟩,rfl,e.symm⟩

variable [Vent]

def Summit.Reads (σ : Summit t Ω) : Prop :=
  ∀ {n}, t.fan.P ≤ n →
    ∀ {x}, t.air.holds n Ω x →
      ∀ {d : l.Imprint Ω}, s.Marks d x →
        ∀ (i) (α), σ.F.bunker.fee i α (σ.site n x) =
          (σ.X i).dome.survey (t.air.season n) (σ.A.D.etch d) (t.air.pair x) α

def Sovereign.Optics (b : Sovereign) := b.Every fun σ => σ.Reads

end OAI.NumberTheory.Langlands.LatticeModifications
