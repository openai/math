module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.NimbusLift

/-!
# Rank and energy, also using finer plaque data

At a column we establish `Column.Forecast` in place of `Column.Story`.
Thus one can verify the section criterion on plaque pieces upstairs,
without changing any model-side or price data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column

open AG Wall

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig} (c : Column X)

abbrev upstairs (w : A.D.Cloud) : Column (X.upstairs w) := ⟨c.C,c.σ,c.L⟩

local notation "Ht" => VDivR X.farm.param
variable {I : Type} {Y : I → Type} {Ω : Type} [MeasurableSpace Ω]

def Forecast (a : Assay Y Ω) (q : Filter I) (r : I → Reading Ω) (b : Ht → Price Y) :=
  ∀ w, (c.upstairs w).Story a q r b

variable {c} {a : Assay Y Ω} {q : Filter I} {r : I → Reading Ω} {b : VDivR X.farm.param → Price Y}

lemma Forecast.story (s : c.Forecast a q r b) : c.Story a q r b := s (.refl _)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
