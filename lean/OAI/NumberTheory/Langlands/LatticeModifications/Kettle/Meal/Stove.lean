module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal.Savor
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Pantry
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal.Spoon
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Steam

/-!
Putting the fire together.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
open Link
attribute [local instance_reducible] Roster.duo

variable {L : Patch l}

namespace Meal

open Topology.Langlands

variable {h : L.Fit} {fan : Fan h.shape} {w : fan.Wrap} {O : Layer h.shape}
  {hh : (1 : ℕ∞) ≤ O.level} {I : Type} {b : I → Wall.Badge h.shape (l.roster Unit).home}
  {K : Type} [Fintype K] [Fintype I]

variable {s : Spark l} {m : ℕ} {X : (s.diadem h m).A.Rig} {d : fan.Dial}

open Canteen Filter
attribute [local instance_reducible] Spark.diadem
variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Orientation l.ground.k] [ChartChow l.ground.k] [Good (pt l.ground.k)]
variable [RecipeLaw h.shape] [NeZero O.level] [l.ground.Valid]
  {M : Meal w hh b K} {r c : ℝ}

structure Stove (w : fan.Wrap) (d : fan.Dial) (b : I → Wall.Badge h.shape (l.roster Unit).home)
    (O : Layer h.shape) [NeZero O.level] (hh : (1 : ℕ∞) ≤ O.level) : Prop where
  bakery : w.Bakery d
  baked : w.Baked d O hh
  co (i) : IsCO (tamper (b i))
  orchard : Orchard b O.level
  pantry : ∃ D, ∃ r : Reading D O, ∃ ν, Pantry r ν

private theorem sealed [NeZero X.O.level]
    (st : Stove w d b O hh) (hp : M.Prepared s r)
    {C : X.farm.Crop} (va : Vault X (l.trace _) C)
    (hb : Orchard b X.O.level)
    {p : Pipe (fun i => (b i).twin) X K}
    (se : p.Seal M.stripe M.g s.t M.m.κ c M.H) :
    M.Savor d c X C := by
  refine ⟨fun a => ∑ i, p.flow i a, ?_, ?_⟩
  · intro x z a
    erw [map_sum,table,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => se.read _ _ _ _)
  · intro u hu
    have hv := se.valid hu
    refine ⟨hv, (p.bill u).reward hv va.honest ?_⟩
    obtain ⟨D,r,ν,pa⟩ := st.pantry
    have belt := M.belt (P := X.O) pa.unit st.co st.orchard hb se.orchard
    have hn : 0 ≤ M.share := mul_nonneg hp.η MeasureTheory.measureReal_nonneg
    have au := se.audit (w := u) va.detect
    exact hp.menu.charge st.bakery st.baked pa va belt hn hp.seasoned au

theorem Stove.frequent [PumpAPI h.shape.duo]
    (st : Stove w d b O hh) (hp : M.Prepared s r)
    (ha : (s.diadem h m).A.Armed)
    (gas : Gas (s.diadem h m).A (fun i => (b i).twin) c r)
    (high : O.level ≤ m)
    (hc : ∀ k ≥ m, ClearLevel h.shape k ∧ ClearLevel h.shape.duo k) :
    ∀ᶠ X : (s.diadem h m).A.Rig in atTop, ∀ [NeZero X.O.level] {C},
      Vault X (l.trace _) C → M.Savor d c X C := by
  filter_upwards [Gas.hot (S := h.shape.duo) gas ha (s.active h m) hp.serves M.masked hp.κ hp.H] with X hx
  intro _ C va
  obtain ⟨ho,ho'⟩ := hc X.O.level X.high
  have hb := ho.orchard st.orchard (high.trans X.high)
  obtain ⟨p,⟨se⟩⟩ := hx (ho'.twins hb)
  exact sealed st hp va hb se

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal
