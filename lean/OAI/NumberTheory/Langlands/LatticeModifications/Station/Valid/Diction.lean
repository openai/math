module
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Voiced
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Clarity.Lucid
public import OAI.NumberTheory.Langlands.LatticeModifications.Judges

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands
open Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} {r : Station I l y} {A : Badges} {U : UFrame I}
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {D : ∀ i, Vox R p (C i)} {f : Fleet R p}

lemma Valid.articulate (hr : r.Valid U A) (hf : f.Clarity l) (ok : S.OkLie)
    (mem : ∀ i, f.has (D i)) : r.Articulate A D U := by
  intro n
  obtain ⟨m,court⟩ := court_of_tier hr.flight ok n
  filter_upwards [court, eventually_all.mpr (hf.joint mem hr m)]
    with i hi good z hz
  have c := hi z hz.tier (fun b hb =>
    (S.chartAt (r.x b).style).cube_mono (Chip.side_le_rim ..) (hz.inside b hb))
  exact ⟨hz.inside,fun b j => (good b z c j).1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Station
