module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.TempoBand

/-!
# Seeing just one face during travel

To move without appealing to any boundary results (entry from chambers),
we can use *one* visible face throughout. The actual palette can be
larger. The "sector" puts a single patch under a palette cap.

We can also use other projections, or many projections in parallel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Travel _root_.CategoryTheory DG

namespace Travel

instance : Canvas Face := ⟨id⟩

variable {N N' C : Type*} [Category* C]

abbrev Tram.see (T : Tram N C) (ρ : Face → Face) : Tram N C where
  obj F := T.obj (ρ F)
  enter F G := T.enter (ρ F) (ρ G)
  incl F := T.incl (ρ F)

abbrev Port.see {T : Tram N C} {T' : Tram N' C} (P : Port T T') (ρ : Face → Face) :
    Port (T.see ρ) (T'.see ρ) where
  move F := P.move (ρ F)

abbrev Cabin.see {σ : Face → Type} {L : ∀ F, Lab (σ F)} (x : Cabin L N) (ρ : Face → Face) :
    Cabin (fun F => L (ρ F)) N where
  hall F := x.hall (ρ F)
  incl F := x.incl (ρ F)
  enter F G := x.enter (ρ F) (ρ G)

variable {K : Type} {U : UFrame K} {M : K → Type*} {T : Tram N C}
  {t : ∀ k, Tram (M k) C}

abbrev UP.see (b : UP U t) (ρ : Face → Face) : UP U (fun k => (t k).see ρ) where
  obj F := b.obj (ρ F)
  map {F _ G} := b.map (F := ρ F) (G := ρ G)
  Cheap {F _ G} := b.Cheap (F := ρ F) (G := ρ G)

abbrev Probe.see {b : UP U t} (P : Travel.Probe T b) (ρ : Face → Face) :
    Travel.Probe (T.see ρ) (b.see ρ) where
  move F := P.move (ρ F)

end Travel

namespace Theme

variable {I : Type} {U : UFrame I} {S : Theme I}

/-- Lower bound g and upper cap F. -/
abbrev Patch.sector (A : S.Patch) (U : UFrame I) (g F : Face) : S.Farm U Face where
  pal H := g ⊆ H ∧ H ⊆ F
  patch _ := A

abbrev Pad (S : Theme I) (U : UFrame I) := Travel.Stop U Face S.Records

abbrev Patch.Apt (A : S.Patch) (g F : Face) (x : S.Pad U) :=
  (A.sector U g F).realm.Apt x

abbrev Patch.Fits (A : S.Patch) (β : TempoBand U) (g F : Face) (x : S.Pad U) :=
  ((A.sector U g F).zone β).Apt x

/-- Travel with constant visibility g. -/
abbrev Patch.walk (A : S.Patch) {C : Type*} [Category* C]
    (t : Tram S.Records C) (g F : Face) (x y : S.Pad U) :
    t.obj g x.data ⟶ t.obj g y.data :=
  (A.sector U g F).ride (t.see (fun _ => g)) x y

end Theme
end OAI.NumberTheory.Langlands.LatticeModifications
