/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Chart

/-!
# Points in a chart

Quotient by normalized tiny d₁, implemented as lower sets.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj
variable (V : C.Chart g) {X Y : V.carrier.Flag}

private def lower (X : V.carrier.Flag) : Set V.carrier.Flag := {Z | V.Tiny (Z.over X)}

/-- Points of a flag cone. -/
def Point :=
  {s : Set V.carrier.Flag // ∃ X, X.Fits g ∧ lower V X = s}

@[no_expose] instance : PartialOrder V.Point := by unfold Point; infer_instance

def showFlag (X : V.carrier.Flag) (hx : X.Fits g) : V.Point :=
  ⟨_,X,hx,rfl⟩

theorem show_surj (p : V.Point) : ∃ X hx, V.showFlag X hx = p :=
  let ⟨X,hx,e⟩ := p.2
  ⟨X,hx,Subtype.ext e⟩

variable {hx : X.Fits g} {hy : Y.Fits g}

theorem show_le : V.showFlag X hx ≤ V.showFlag Y hy ↔ V.Tiny (X.over Y) := by
  change lower V X ⊆ lower V Y ↔ _
  constructor
  · exact fun h => h (show X ∈ lower V X from show V.Tiny _ by rtrop [X.over_self])
  · intro h Z e; change V.Tiny (Z.over X) at e
    change V.Tiny (Z.over Y)
    rtrop [Z.over_triangle X Y,Z.over_nonneg Y]

theorem show_eq : V.showFlag X hx = V.showFlag Y hy ↔ V.Tiny (X.d₁ Y) := by
  rw [le_antisymm_iff,V.show_le,V.show_le,Flag.d₁]
  rtrop [X.over_nonneg Y,Y.over_nonneg X]

theorem show_mono (h : X ≤ Y) : V.showFlag X hx ≤ V.showFlag Y hy := by
  rw [V.show_le,Flag.over_of_le h]; rtrop only

instance : Law V.Point (Flag.space C).witness :=
  Law.present (fun X p => ∃ hx, V.showFlag X hx = p)

instance : AllLegal V.Point :=
  ⟨fun p => let ⟨X,hx,e⟩ := V.show_surj p; legal_present (legal_all X) ⟨hx,e⟩⟩

@[legal] theorem legal_showFlag : Legal (@showFlag G g κ C) := by
  legal_intro I v hv x hx f hf
  exact (plot_present _ _).mpr ⟨_,hx,fun i => ⟨f i,rfl⟩⟩

theorem exists_showFlag {I : NSA.Obj} [Testable I] {v : I → C.Chart g}
    {p : ∀ i, (v i).Point} (h : Legal p) :
    ∃ x : ∀ i, (v i).carrier.Flag, Legal x ∧ ∃ hx : ∀ i, (x i).Fits g,
      p = fun i => (v i).showFlag (x i) (hx i) := by
  obtain ⟨x,l,e⟩ := (legal_family_present_iff _ p).mp h
  choose hx k using e
  exact ⟨x,l,hx,(funext k).symm⟩

end OAI.NumberTheory.RankCircuits.HX.Chart
