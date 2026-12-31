module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal

/-!
Aprons become stripes; joint trace coverage fraction.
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

open Canteen

omit [Fintype K] [Fintype I]

def stripe (M : Meal w hh b K) (i) : Stripe (b i).twin (l.setting (Bool × Unit)) where
  good := (M.apron i).A
  mask := (M.apron i).mask
  binary := (M.apron i).binary
  hit d hd := by
    obtain ⟨j,hj,h⟩ := (M.apron i).hit d |>.mp hd
    exact ⟨j,(mem_twin _ _).mpr (fun i => hj (i,())),h⟩

theorem masked (M : Meal w hh b K) (i d) (hm :
    ∃ j ∈ (b i).twin.stabilizer, MulOpposite.op j • d ∈ (M.stripe i).good) :
    (M.stripe i).mask d = 1 := by
  obtain ⟨j,hj,hjd⟩ := hm
  exact ((M.apron i).hit d).mpr ⟨j,fun k => (mem_twin _ _).mp hj k.1,hjd⟩

open _root_.MeasureTheory

lemma pos [l.ground.Valid] (b : Wall.Badge h.shape (l.roster Unit).home)
    (co : IsCO (tamper b)) : 0 < (l.roster Unit).Haar.real b.stabilizer := by
  rw [haar]
  exact ENNReal.toReal_pos (co.isOpen.measure_pos _ ⟨1, (tamper b).one_mem⟩).ne'
    co.isCompact.measure_ne_top

theorem belt [l.ground.Valid] {P : Layer h.shape.duo}
    {D : Setting (l.roster Unit)} {ν : D.Trace} (M : Meal w hh b K)
    (hu : ν 1 = 1) (co : ∀ i, IsCO (tamper (b i)))
    (ho : Orchard b O.level)
    (ho' : Orchard b P.level) (hd : Orchard (fun i => (b i).twin) P.level) :
    Belt b (fun i => (b i).twin) M.stripe O P ν (l.trace (Bool × Unit)) M.share where
  orchard := ho
  orchard' := hd
  orchard'' := ho'
  match_low _ _ := rfl
  positive i := hu.symm ▸ div_pos zero_lt_one (pos _ (co i))
  labels := by
    by_contra! he
    have : (1 : LocallyConstant D.Stone ℝ) = 0 := by ext i; exact isEmptyElim i
    rw [this,map_zero] at hu
    exact zero_ne_one hu
  size i := by
    have hp := pos _ (co i)
    rw [hu, haar_twin, le_div_iff₀ (pow_pos hp 2), div_mul_eq_mul_div,
      div_mul_eq_mul_div, pow_two, one_mul, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne', haar]
    exact (M.apron i).volume

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal
