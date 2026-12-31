module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Border
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Wages

/-!
# Ingress on legitimate Vigils

The tariff may be any valid fee in the legend
(at the specified open-border patch).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ingress

open CategoryTheory.Langlands
open Filter Supply Custodian Lander Emolument PressureRoots
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  [LocalCore C] [SemTensor C] [TailTensor C]
  {v : Vigil x U y} {π : Legend.Patch l}

/-- Typically, sampling takes place at a valid station. -/
def Open (π : Legend.Patch l) (v : Vigil x U y) : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A →
    (v.year i).CI ∧ v.H.has D ∧ v.Z = A.slots ∧
    ∃ t, (Terrain.land v.a.T t v.a.z).Valid (v.year i) A ∧
      π.OpenAt v.G t.venue

/-- Like Painted, but remembers *which* patch. -/
theorem opened {f dimmer} (w : v.a.Wages v.H π dimmer f)
    (p : v.a.Paletted π f v.g v.G v.t) : Open π v := by
  filter_upwards [w.episodes, p.rigid] with i e hp A ok
  obtain ⟨t,wt,op,_⟩ := hp
  have m := (e t wt).morning.mono ok.subset
  exact ⟨(e t wt).ci, m.member i, p.slots.trans ok.slots.symm, t, m.station, op⟩

theorem Open.forecast (h : Open π v) :
    ∀ᶠ i in U.f, ∀ A, v.ok i A → ∃ t, (Terrain.land v.a.T t v.a.z).Valid (v.year i) A := by
  filter_upwards [h] with i hi A ok
  obtain ⟨_,_,_,t,valid,_⟩ := hi A ok
  exact ⟨t, valid⟩

theorem Open.same (h : Open π v) (st : Still π) {b : v.Fee} (hb : v.G.O.Valid b) :
    ∀ᶠ i in U.f, ∀ A, v.ok i A →
      ∀ᶠ j in (v.year i).f, ∀ x x' : (v.a.T j).poses A,
        Reframe x x' → b (v.G.loc x) = b (v.G.loc x') := by
  filter_upwards [h] with i hi A ok
  obtain ⟨_,_,hz,t,valid,op⟩ := hi A ok
  exact st valid hz op.ok hb.mem

theorem Open.lasts [StarTensor C] [WindowTensor C] (h : Open π v) (bd : Border π v.H)
    {b : v.Fee} (hb : v.G.O.Valid b) :
    ∀ᶠ i in U.f, ∀ A, v.ok i A →
      (∀ᶠ j in (v.year i).f, ∀ x x' : (v.a.T j).poses A,
        Reframe x x' → b (v.G.loc x) = b (v.G.loc x')) ∧
      Ripple (v.year i) D v.a.T v.fuel.gears (fun j => A.withZoom (v.a.z j))
        (Z := A.slots) (fun _ x => b (v.G.loc x)) := by
  filter_upwards [h, h.same bd.still hb] with i hi hi' A ok
  obtain ⟨ci,m,hz,t,valid,op⟩ := hi A ok
  exact ⟨hi' A ok, bd.ripple m valid hz op hb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ingress
