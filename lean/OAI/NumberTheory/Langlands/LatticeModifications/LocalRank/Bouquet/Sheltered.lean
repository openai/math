module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bank.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Anchoring

/-!
# Choice of bank for Local Rank
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet

open Filter PressureRoots
variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}

/-- The pressure of local boxes can be read in any bank testing all
the transported points (up to a choice of tier for each absolute depth).
For example, the fastest-side bank, as in taking anchors in the
fastest chart, or the joint bank. -/
def Sheltered (b : Bouquet r) (U : UFrame I) (A : Badges) (bank : Bank) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ n, ∀ᶠ i in U.f,
    ∀ x ∈ b.domain A t false i, ⟨i,x⟩ ∈ bank.tier r A n

def facing (b : Bouquet r) : Bank :=
  .facing (fun k => (b.slot k).side)

lemma sheltered (hb : b.Ready U A) (ahead : ∀ q : l.Quake, q.Ahead) :
    b.Sheltered U A b.facing :=
  fun _ ht => (hb.anchored ahead ht false).exists

lemma sheltered_joint (hb : b.Ready U A) (ahead : ∀ q : l.Quake, q.Ahead) :
    b.Sheltered U A .joint := by
  intro t ht
  obtain ⟨n,h⟩ := (hb.anchored ahead ht false).exists
  exact ⟨n,h.mono (fun _ hi x hx => ⟨(hi x hx).1,fun k => ⟨_,(hi x hx).2 k⟩⟩)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet
