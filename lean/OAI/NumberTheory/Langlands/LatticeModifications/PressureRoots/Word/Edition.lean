module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bulletin
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSeat

/-!
# Model prices and pressure statements

`Word.height`: heights evaluated on string-pairs with
plaque label, using the framing of the initial chamber;
read off *vertically* at the model.
`Edition` records the pressure results for one model
with specified L and crop.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open AG Wall Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type}

namespace Word
variable (w : Word l)

abbrev rise : Rise l w.a.slots :=
  ⟨fun i => w.shape i, fun i d => (w.gallery i i.prop).neutral d⟩

abbrev guard : w.rise.Guard w.shape w.a.slots :=
  ⟨.refl _, fun _ => rfl⟩

abbrev tags : w.rise.Tags := w.guard.tags w.v

variable (D : Diadem w.rise) (X : D.Rig)

local notation "Scene₀" z:max => w.rise.scene w.rise.base z


def measure {z : w.rise.Tags} (x : w.rise.Sites z)
    (f : (Scene₀ z).Framed) : VDivR X.farm.param →ₗ[ℝ] ℝ :=
  X.M.measure X.r D.stamp.t f.pilot (w.rise.stone z x)

def height (h) {z : w.rise.Tags} (x : w.rise.Sites z) :=
  w.measure D X x (w.rise.costume z x) h


abbrev costs (r : Run I w) (h : VDivR X.farm.param) : Price (r.station.poses w.a) :=
  fun x => w.height D X h (w.guard.sites (v := r.v x.1) le_rfl x.2)

structure Edition (c : Column X) (Λ : Lab S p) : Prop where
  calibrated : X.M.Calibrated X.r D.stamp.t (Scene₀ w.tags)
  repr (a : Lab.Trial Λ w) (h) :
    ∀ᶠ i in a.U.f, let z := w.guard.tags (a.r.v i)
      ∀ x : w.rise.Sites z, ∀ f : (Scene₀ z).Framed,
        f.strings = Rise.strings w.rise.base x →
        w.height D X h x = w.measure D X x f h
  bounded (h) : ∃ K, ∀ z, ∀ x : w.rise.Sites z, |w.height D X h x| ≤ K
  honest : c.C.Honest
  degree : w.volume = ∑ i, c.mass 0 i
  forecast (a : Lab.Trial Λ w) (r) :
    c.Forecast a.test a.U.f r (w.costs D X a.r)

variable {w D X} {c : Column X} {Λ : Lab S p}

lemma Edition.story (ed : w.Edition D X c Λ) (a : Lab.Trial Λ w) (r) :
    c.Story a.test a.U.f r (w.costs D X a.r) :=
  (ed.forecast a r).story

end Word
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
