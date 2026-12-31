module

public import OAI.NumberTheory.Langlands.Shutter.Glimpse
public import OAI.NumberTheory.Langlands.Shutter.Transport

/-! Restricting localization to a subpanel. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Shutter.Glimpse
open Filter
variable {C D : Ac} [Abel C] [Abel D] {X : C} {Y : D}
  [Ranked (Sb X)] [Ranked (Sb Y)] [RankCC (Sb X)] [RankCC (Sb Y)]
  (h : RankHom (Sb X) (Sb Y))
attribute [local instance] Ranked.completeLattice

def hull (V : Sb Y) := ⨅ U, ⨅ (_ : V ≤ h U), U

lemma hull_le {V U} : hull h V ≤ U ↔ V ≤ h U := by
  constructor
  · intro e
    apply le_trans _ (h.monotone e)
    simp [hull,h.map_iInf]
  · exact fun e => iInf₂_le U e

lemma le_hull (V) : V ≤ h (hull h V) := (hull_le h).mp le_rfl

def restrict (g : Glimpse Y) : Glimpse X where
  ultra := g.ultra.map (hull h)
  ne := show ∀ᶠ V in g.f, hull h V ≠ ⊥ from g.ne.mono fun V e z => by
    apply e
    have a := le_hull h V
    simpa [z] using a

variable {h} {g : Glimpse Y}

lemma restrict_at {U} : (g.restrict h).At U ↔ g.At (h U) :=
  eventually_congr (f := g.f) (Eventually.of_forall fun _ => hull_le _)

lemma Value.restrict {r : ℝ → Shutter X} {x}
    (p : g.Value (fun t => (r t).map h) x) :
    (g.restrict h).Value r x :=
  ⟨fun e => restrict_at.mpr (p.high e), fun e => restrict_at.mpr (p.low e)⟩

end OAI.NumberTheory.Langlands.Shutter.Glimpse
