module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallReservoir

/-!
# Ledger constraints

A helper for `eventually`-style assembly of a reservoir fulfilling
multiple service specs, using a single ledger recipe to ensure compatibility.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir

open Filter

structure Aquifer where
  claim {R : Roster} {S : Shape R} {A : Ordnance S} :
    A.D.Trace → A.bunker.Ledger → Prop

namespace Aquifer
variable {R : Roster} {S : Shape R} (q : Aquifer)

def Supplies (A : Ordnance S) : Prop :=
  S.RankOne → ∀ ν, A.D.Average ν →
    ∃ L : A.bunker.Ledger,
      q.claim ν L ∧ L.Paid ∧
      ∀ (X : A.Rig) w, (L.crop X).gross (X.farm.hrz w) = S.volume w

def Valid : Prop :=
  ∀ {R : Roster} (S : Shape R), ∀ᶠ A in S.ordHigh, q.Supplies A

/-- Exact realization. Thus no problem using an epoch built from an
official ledger and extra tools (if nothing else we can use the
pre-existing armed, body, etc. proofs in an already accepted epoch).
-/
structure Fits (r : Reservoir) : Prop extends r.Flows where
  takes {R : Roster} {S : Shape R} {A : Ordnance S} {ν : A.D.Trace} {e : A.Epoch} :
    r.accept ν e → q.claim ν e.ledger
  gives {R : Roster} {S : Shape R} {A : Ordnance S} {ν : A.D.Trace} {e : A.Epoch} :
    S.RankOne → r.min S ≤ A.floor → A.D.Average ν →
    q.claim ν e.ledger → r.accept ν e



/-- Tests after taking the minimal level high enough. -/
def full : Filter Reservoir where
  sets := {s | ∃ n : Threshold, ∀ r, q.Fits r →
    (∀ {R : Roster} (S : Shape R), n S ≤ r.min S) → r ∈ s}
  univ_sets := ⟨fun _ => 0, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨n,h⟩ h'
    exact ⟨n,fun r hr hl => h' (h r hr hl)⟩
  inter_sets := by
    rintro s t ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨fun S => max (n S) (m S),
      fun r hr hl =>
        ⟨hn _ hr fun S => le_of_max_le_left (hl S),
         hm _ hr fun S => le_of_max_le_right (hl S)⟩⟩

lemma fits : ∀ᶠ r in q.full, q.Fits r :=
  ⟨fun _ => 0,fun _ h _ => h⟩

lemma high (μ : Threshold) :
    ∀ᶠ r in q.full, ∀ {R : Roster} (S : Shape R), μ S ≤ r.min S :=
  ⟨μ,fun _ _ h _ => h⟩

lemma high_for (p : ∀ {R : Roster} {S : Shape R}, Ordnance S → Prop)
    (h : ∀ {R : Roster} (S : Shape R), ∀ᶠ A in S.ordHigh, p A) :
    ∀ᶠ r in q.full, ∀ {R : Roster} {S : Shape R} (A : Ordnance S), r.min S ≤ A.floor → p A :=
  ⟨fun S => (Shape.eventually_ordHigh.mp (h S)).choose, by
    intro r _ hr
    change ∀ _ _ _, _ → _
    intro R S A hA
    exact (Shape.eventually_ordHigh.mp (h S)).choose_spec A ((hr S).trans hA)⟩

lemma high_accept (p : ∀ {R : Roster} {S : Shape R}, Ordnance S → Prop)
    (h : ∀ {R : Roster} (S : Shape R), ∀ᶠ A in S.ordHigh, p A) :
    ∀ᶠ r in q.full, ∀ {R : Roster} {S : Shape R} {A : Ordnance S}
      {ν : A.D.Trace} {e : A.Epoch}, r.accept ν e → p A := by
  filter_upwards [q.high_for p h,q.fits] with _ high fits _ _ _ _ _ ha
  exact high _ (fits.high ha)

variable {q}
lemma full_neBot (r : Reservoir) (hr : q.Fits r) : q.full.NeBot := by
  refine Filter.neBot_iff.mpr ?_
  intro e
  obtain ⟨μ,h⟩ : ∅ ∈ q.full := by rw [e]; exact trivial
  refine h (r.raise μ) ?_ (fun _ => le_max_right _ _)
  exact {
    toFlows := hr.toFlows.raise μ
    takes := fun h => hr.takes h.1
    gives := fun h1 hl hv hc =>
      ⟨hr.gives h1 (le_of_max_le_left hl) hv hc,le_of_max_le_right hl⟩
  }

end Aquifer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
