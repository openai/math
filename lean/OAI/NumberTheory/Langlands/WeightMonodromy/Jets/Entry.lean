module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Mesh
public import OAI.NumberTheory.Langlands.WeightMonodromy.Projector

/-!
# Finite entry and zoom

Statement of jet construction theorem at individual sites, and the
ultralimit zoom pressure candidates (anchor short slots).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open EN MT Thick Filter

variable {p : ℕ} [Fact p.Prime]

/-- Jets produced with a working optic. -/
inductive Built (m : Mode) : {g : Geo finiteKit} → Jets g p → Prop
  | mk {B : Bank} [B.OK] (O : Optic B p m) [O.OK] : Built m (makeJets O)

/-- Finite construction theorem. -/
class Entry : Prop where
  physical {p : ℕ} [Fact p.Prime] {m : Mode} {B : Bank} [B.OK]
    (O : Optic B p m) [O.OK] :
    Physical O (makeJets O)

abbrev series {gs : ℕ → Geo finiteKit} (d : ∀ j, Jets (gs j) p) (K : GField)
    (σ : K →+* Cp p) :=
  fun j => (d j).slots K σ

/-- Zoom pressure candidates. This does not require a world. -/
class Closeup : Prop where
  short [EmCoreTheorem] {gs : ℕ → Geo finiteKit}
    [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    {G : Geo kit} [Control G] [Split G] (L : GeoLimit gs G)
    {a : Nat.Primes} [Fact a.val.Prime] (d : ∀ j, Jets (gs j) a)
    (h : ∀ᶠ j in U.f, Built .zoom (d j))
    (K : GField) (σ : K →+* Cp a) :
    ShortTests L (series d K σ) a

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
