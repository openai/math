module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.BaseBasic
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! # Joint kernel unless column covers stably -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

open scoped Ac
open Transverse

variable {ι : Type} [Fintype ι]

private theorem kernel {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
    (h : Strong (len C)) {Y : C} (g : ι → Mor Y Y) :
    (∃ (Z : C) (a : ι → Mor (Y ⊗ₒ Z) (Y ⊗ₒ Z)), len C Z = 1 ∧
      ∑ i, g i ▷ₐ Z ≫ₐ a i = aid _) ∨
    (∃ (Z : C) (f : Mor Z Y), f ≠ 0 ∧ ∀ i, f ≫ₐ g i = 0) := by
  let G : ι → C := fun _ => Y
  let j : Mor Y (bipro G) := bipro.lift g
  by_cases k : j.Monic
  · left
    have c : (TFun.id C).Compresses (len C) := h.universal.compresses (fun _ => rfl)
    obtain ⟨Z,hz,r⟩ := c.ambient Y k rfl
    obtain ⟨s,e⟩ := r.split
    change (tRight Z).map (bipro.lift g) ≫ₐ s = aid _ at e
    erw [bipro.lift_eq_sum,AF.map_sum,Mor.sum_seq] at e
    refine ⟨Z,fun i => bipro.incl G i ▷ₐ Z ≫ₐ s,hz,Eq.trans ?_ e⟩
    apply Finset.sum_congr rfl
    intro i _
    erw [← Mor.seq_assoc,← wr_seq]; rfl
  · right
    refine ⟨_,j.ker.incl,?_,?_⟩
    · intro n
      apply k
      rw [Mor.monic_iff_ker,← j.ker.range_incl,n,Mor.range_zero]
    · intro i
      rw [← bipro.lift_proj (X := G) g i, ← Mor.seq_assoc,
        j.exact_ker.seq_eq_zero, Mor.zero_seq]

open ArithmeticIntersections.Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) [L.CoreScores]

private theorem weak {Y : B.R.N} (f : Mor Y Y) (Z : B.R.N) :
    B.R.nWeak.map (f ▷ₐ Z) = B.R.nWeak.map f ▷ₐ B.R.nWeak Z := by
  have h := Bundle.map_tensor (B.R.ofN Y) (B.R.ofN Z) (B.R.ofN Y) (B.R.ofN Z) f (aid _)
  rw [Bundle.map_aid] at h
  exact h

private theorem uncover' (h : Strong (len B.R.N)) {Y : B.R.N} (g : ι → Mor Y Y) :
    Covers L.wires (fun i => B.R.nWeak.map (g i)) ∨
    Joint L.wires (fun i => B.R.nWeak.map (g i)) := by
  rcases kernel h g with ⟨Z,a,hz,e⟩|⟨Z,f,n,k⟩
  · left
    refine ⟨B.R.nWeak Z,fun i => B.R.nWeak.map (a i),?_,?_⟩
    · change 0 < B.R.rkNG _
      rw [B.R.rkNG_aid]
      exact zero_lt_one.trans_eq hz.symm
    · have p := congrArg B.R.nWeak.map e
      simp only [AF.map_sum, AF.map_seq,weak,AF.map_aid] at p
      exact p
  · right
    refine ⟨B.R.nWeak Z,B.R.nWeak.map f, (L.clear_iff_integral _).mpr ⟨f,rfl⟩,?_,?_⟩
    · exact fun p => n (B.R.faithful_nWeak (p.trans (B.R.nWeak.map_zero _ _).symm))
    · intro i
      have p := congrArg B.R.nWeak.map (k i)
      rw [AF.map_seq,AF.map_zero] at p
      exact p

public theorem uncover (h : Strong (len B.R.N)) {Y : B.R.NG} (g : ι → Mor Y Y)
    (hg : ∀ i, L.wires.score.Clear (g i)) :
    Covers L.wires g ∨ Joint L.wires g := by
  let X := (B.R.neutral_ofNG Y).inN
  have e i : ∃ f : Mor X X, B.R.nWeak.map f = g i :=
    (L.clear_iff_integral _).mp (hg i)
  choose f k using e
  erw [← funext k]
  exact uncover' L h f

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

