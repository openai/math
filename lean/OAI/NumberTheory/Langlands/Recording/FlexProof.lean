module

public import OAI.NumberTheory.Langlands.Recording.FlexExtension
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Reduction
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.NumberTheory.Langlands.Recording.Catalyst
import OAI.NumberTheory.Langlands.AbelRat
import OAI.NumberTheory.Langlands.UFrame.Moves
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.Serre.AbelBasic

/-!
# Flexibility via splitting and catalytic approximation
-/

namespace OAI.NumberTheory.Langlands.Recording

open ArithmeticIntersections

open scoped Ac
open Filter

def Retracts (D : Ac.{0}) [Abel D] := ∀ {X Y : D} (i : Mor X Y), i.Monic → ∃ p, i ≫ₐ p = aid X

lemma split (s : Split.Statement)
    (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C] :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D) (_ : TensorMeasured D)
      (_ : QLinear D) (F : TFun C D), F.Scales 1 ∧ Retracts D := by
  obtain ⟨D,_,_,_,_,ψ,F,hF,-,hl,-,r⟩ := s C ℚ (algebraMap ℚ _)
  refine ⟨D,_,_,_,inferInstance,⟨?_⟩,F,AF.scales_one_iff.mpr ⟨hF,hl⟩,@r⟩
  intro X n hn
  apply (Mor.isUnit_iff _).mp
  change IsUnit (n : Mor X X)
  rw [← map_natCast ((tScalarHom X).comp ψ)]
  exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (by positivity))


lemma retractQuo {C : Ac.{0}} [Abel C] (r : Retracts C)
    {S : Serre C} (Q : S.Quo) : Retracts Q.cat := by
  intro A B i hi
  obtain ⟨s,e⟩ := Q.sub_surj (X := Q.repr B) i.range
  change (Q.F.map s.incl).range = i.range at e
  let a := (Q.exact s.short).monic.iso hi e
  have ha : a.hom ≫ₐ i = Q.F.map s.incl := by simp [a]
  obtain ⟨p,hp⟩ := r s.incl s.incl_monic
  refine ⟨Q.F.map p ≫ₐ a.hom,a.hom_epic.cancel.mp ?_⟩
  rw [← Mor.seq_assoc, ha, ← Mor.seq_assoc, ← AF.map_seq, hp]
  simp

lemma retractSeq {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (r : ∀ i, Retracts (C i)) (P : ULPlan U C) : Retracts P.Seq := by
  intro A B i hi
  choose p hp using fun j => r j _ ((P.seq_monic_iff _).mp hi j)
  refine ⟨P.seqMor _ _ p,P.seqMor_ext ?_⟩
  intro j
  simp [hp]


variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

open scoped Topology

lemma flexUltra (h : SmallBattery C) (r : Retracts C) :
    Flex (UFrame.omega.ranked (fun _ => C)).cat where
  retract := @retractQuo _ _ (retractSeq (fun _ => r) _) _ (ULPlan.quo _)
  embed X Y hl := by
    let U := UFrame.omega
    let P := U.ranked (fun _ => C)
    let ℓ := len P.cat
    choose b i hb hi using fun n => Catalyst.approximate h (X.rep n) (Y.rep n) n
    let B := P.obj b ⟨2,Eventually.of_forall fun n => (hb n).2⟩
    refine ⟨B,P.map _ _ i,?_,?_⟩
    · exact zero_lt_one.trans_le (ge_of_tendsto (U.ranked_transfers _ B)
        (Eventually.of_forall fun n => (hb n).1))
    · apply (len_faithful P.cat).monic_of_rk
      apply le_antisymm (ℓ.rk_le_src _)
      rw [len_tObj]
      have hd : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) U.f (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
            (a := (1 : ℝ))).mono_left UFrame.omega_le_atTop)
      have t := U.ranked_transfers (fun _ => C)
      simpa only [U,min_eq_left hl,mul_one] using
        le_of_tendsto_of_tendsto ((((t X).min (t Y)).mul hd).mul (t B))
          (t.rk (X ⊗ₒ B) (Y ⊗ₒ B) i) (Eventually.of_forall hi)

public theorem flex_of_split (s : Split.Statement) : HasFlexExtension where
  extend {C} _ _ _ _ _ h := by
    obtain ⟨D,_,_,_,_,_,F,hF,r⟩ := split s C
    let U := UFrame.omega
    exact ⟨(U.ranked (fun _ => D)).cat,_,_,_,inferInstance,inferInstance,inferInstance,
      flexUltra (h.via hF) r,F.seq (U.rankedDiagT D),hF.seq_one (U.rankedDiag_scales D)⟩

end OAI.NumberTheory.Langlands.Recording
