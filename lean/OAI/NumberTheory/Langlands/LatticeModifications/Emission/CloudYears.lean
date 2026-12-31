module

public import OAI.NumberTheory.Langlands.Cloud.WidenCloud
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

/-!
# Years at varying widths in fixed Clouds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter
open scoped Ac
local notation "Win" => {x : ℝ // 0 < x}

structure CloudYears (K : Ac.{0}) [Tensor K] {I : Type} (S : Theme I)
    (A : I → Cloud) [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}] where
  gear (i) : (S i).Record → Graded (A i).bench.N Grade
  rolesSeed : I → Set ℕ
  rolesTest : I → Set ℕ
  regionSeed (i) : (A i).bench.S.Region
  regionTest (i) : (A i).bench.S.Region
  stampAux (i) : ℚ → (A i).bench.N
  wires (i) : TFun K (A i).bench.N
  τ (i) (w : Win) : AT (AF.id ((A i).armor.socket w).H.C) (AF.id _)
  factor : I → Win → ℝ
  pos (i w) : 0 < factor i w

namespace CloudYears

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {A : I → Cloud} [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}]
    (x : CloudYears K S A)

abbrev lamp (i) (w : Win) : Lamp (A i).bench :=
  ⟨_, (A i).armor.eye w, x.τ i w, x.factor i w, x.pos i w⟩

abbrev years (w : Win) : Years K S :=
  fun i => ⟨_, x.gear i, x.rolesSeed i, x.rolesTest i, x.regionSeed i, x.regionTest i,
    x.stampAux i, x.lamp i w, x.wires i⟩

abbrev pair (w v : Win) : PairYears K S := ⟨x.years w, fun i => x.lamp i v⟩

variable {w v : Win} (U : UFrame I) (h : w ≤ v)

abbrev slides (h : w ≤ v) : (x.pair w v).Slides := fun i => (A i).slide h

lemma regular : (x.pair w v).Regular U ((w : ℝ) / v) (x.slides h) :=
  ⟨div_pos w.property v.property, _, tendsto_const_nhds, .of_forall fun i => (A i).slide_valid h⟩

include h in
lemma spans : (x.pair w v).Spans U ((w : ℝ) / v) := ⟨_, x.regular U h⟩

end CloudYears

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
