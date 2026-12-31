module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Dessert
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.IceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx

/-!
From census activations and river flow to warmth.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link
attribute [local instance_reducible] Roster.duo

variable {L : Patch l}

variable [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]
open Filter
open scoped Flume
variable [Flume]
attribute [local instance_reducible] Spark.diadem

theorem cold {f : Fleet R p} {c : Census} {r : Reservoir} (hb : c.Basic)
    (flows : FlowsInto r c) (hr : Reservoir.wellspring.Fits r)
    (avg : (l.setting (Bool × Unit)).Average (l.trace _)) (ice : IceLaw f l c)
    (h : L.Fit) [RowsAPI l.ground.k] [h.shape.duo.RateAPI] :
    Cold f h := by
  intro s
  have ht : ∀ᶠ m in atTop, (s.diadem h m).High c.min :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  filter_upwards [ht] with m high
  obtain ⟨k,hk⟩ := hb.issue (s.diadem h m) (fun _ => Or.inl h.ordinary) high
  refine ⟨k, ice k hk, fun X _ => ?_⟩
  obtain ⟨hf,he⟩ := hr.takes (flows.accept hk)
  rw [Crown.crop, he]
  exact vault (S := h.shape.duo) hf X avg.toBalanced

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
