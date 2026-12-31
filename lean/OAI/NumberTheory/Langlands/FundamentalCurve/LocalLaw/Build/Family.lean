module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BoxLaws

/-!
# The input box family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set
/-- Box-law input and relevant place hypotheses. -/
structure Family (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D] where
  raw : BoxFamily D
  good : GoodBoxFamily raw
  inv : (vol (D := D)).IsInvInvariant
  central : ∃ a : D, a ∈ Subgroup.center D ∧ 0 < time a
  discrete : 0 < period D → range (time : D → ℝ) = (AddSubgroup.zmultiples (period D) : Set ℝ)
  unit : 0 < period D → vol {a : D | time a = 0} = ENNReal.ofReal (period D)

/-- Positive real vector (width, price). -/
@[ext] structure Vec (I : Type) where
  val : I → ℝ
  pos : ∀ i, 0 < val i

variable {I : Type}

namespace Vec

instance : CoeFun (Vec I) (fun _ => I → ℝ) := ⟨val⟩

def const (a : ℝ) (h : 0 < a) : Vec I := ⟨fun _ => a, fun _ => h⟩

instance : One (Vec I) := ⟨const 1 zero_lt_one⟩
instance : Nonempty (Vec I) := ⟨1⟩

def along {J} (w : Vec I) (e : J → I) : Vec J :=
  ⟨fun j => w (e j), fun _ => w.pos _⟩

@[simp] theorem one_apply (i : I) : (1 : Vec I) i = 1 := rfl
@[simp] theorem const_apply (a h) (i : I) : const a h i = a := rfl
@[simp] theorem along_apply {J} (w : Vec I) (e : J → I) (j) : w.along e j = w (e j) := rfl

instance : PartialOrder (Vec I) := PartialOrder.lift val (fun _ _ => Vec.ext)

instance : IsDirectedOrder (Vec I) where
  directed a b := ⟨⟨a.val ⊔ b.val, fun i => (a.pos i).trans_le (le_max_left ..)⟩,
    (fun _ => le_max_left ..), fun _ => le_max_right ..⟩

theorem tendsto (i : I) : Tendsto (fun w : Vec I => w i) atTop atTop :=
  tendsto_atTop.2 fun a =>
    (eventually_ge_atTop (const (max 1 a) (zero_lt_one.trans_le (le_max_left ..)) : Vec I)).mono
      fun _ h => (le_max_right ..).trans (h i)

variable [Fintype I]

theorem wide {α} {w : α → Vec I} {u : Filter α}
    (h : ∀ i, Tendsto (fun n => w n i) u atTop) : Tendsto w u atTop :=
  tendsto_atTop.mpr fun v => (eventually_all.mpr fun i => (h i).eventually (eventually_ge_atTop (v i)))

end Vec
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
