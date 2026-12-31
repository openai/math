module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchPressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Grid.AngleRigidity
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.ImagSplit

import OAI.NumberTheory.Langlands.ArchBlocks
import OAI.NumberTheory.Langlands.ArchMatch
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Long-pulse arch score over ℚ and imaginary quadratic fields

Split off the real-place correction in terms of integer j-trace.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField Grid

section

open Langlands.ArchBlock

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]
  (P : Param (LocalWeil L)) (σ : L →+* ℂ)


private lemma angle_blocks :
    tally (P.weights σ) angleGap =
      tally P.archBlocks (fun b => tally b.weights angleGap) := by
  rw [Param.weights]
  split
  · rw [tally_bind]
  · rw [tally_map]
    simp only [angleGap, Int.natAbs_neg, tally_bind]
    rfl

private lemma complex_score (hc : absDegree L = 2) :
    tally P.shifts residual = 2 * tally (P.weights σ) angleGap := by
  rw [angle_blocks, Param.shifts, tally_bind, ← tally_mul_left]
  refine tally_congr (fun b hb => ?_)
  have hd := (Param.degree_of_mem_archBlocks hb).trans hc
  cases b with
  | real => cases hd
  | plane => cases hd
  | complex k s =>
      simp [ArchBlock.shifts, weights, residual, angleGap, gapPair, add_comm s]
      ring

private lemma char_j :
    P.char (LocalWeil.j L) = tally P.archBlocks (fun b => b.jChar 1) := by
  simpa [tally] using P.char_arch_neg 1

private lemma real_block {b : ArchBlock} (hd : b.degree = 1)
    (hw : ∀ a ∈ b.weights, a.2 = 0) :
    tally b.shifts residual =
      tally b.weights angleGap - gap 1 * (b.jChar 1).re := by
  cases b with
  | complex => cases hd
  | real e s =>
    have : s = 0 := hw (0,s) (by simp [weights])
    subst s
    fin_cases e <;>
      simp [ArchBlock.shifts, weights, jChar, complexChar, weightChar,
        residual, gap_zero, angleGap, gapPair_zero]
    ring
  | plane k s =>
    simp [ArchBlock.shifts, weights, jChar, residual, angleGap, gapPair, add_comm s]
    ring


private lemma real_score (hr : absDegree L = 1)
    (hw : ∀ a ∈ P.weights σ, a.2 = 0) :
    tally P.shifts residual =
      tally (P.weights σ) angleGap - gap 1 * (P.char (LocalWeil.j L)).re := by
  have he {f : ArchBlock → ℂ} :
      (tally P.archBlocks f).re = tally P.archBlocks (fun b => (f b).re) :=
    map_tally _ _ Complex.reAddGroupHom
  rw [angle_blocks, Param.shifts, tally_bind, char_j, he, ← tally_mul_left, ← tally_sub]
  refine tally_congr fun b hb =>
    real_block ((Param.degree_of_mem_archBlocks hb).trans hr) (fun a ha => ?_)
  rw [Param.weights] at hw
  split at hw
  · exact hw a (Multiset.mem_bind.mpr ⟨b, hb, ha⟩)
  · exact hw (-a.1,a.2) (Multiset.mem_map.mpr ⟨a, Multiset.mem_bind.mpr ⟨b, hb, ha⟩, rfl⟩)

private lemma j_int : ∃ n : ℤ, P.char (LocalWeil.j L) = ↑n := by
  induction P using Param.arch_induction with
  | zero => exact ⟨0, by simp⟩
  | add P Q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨n+m, by simp [hn, hm]⟩
  | block b hd =>
    rw [char_param_j hd]
    cases b with
    | real e => exact ⟨(-1)^e.val, by simp [jChar, complexChar, weights, weightChar]⟩
    | plane => exact ⟨0, by simp [jChar]⟩
    | complex => exact ⟨1, by simp [jChar, complexChar, weights, weightChar]⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

section
variable (P Q : Param (ZF K e)) (v : InfinitePlace F)

lemma j_integer : ∃ n : ℤ, P.jTrace v = ↑n := by
  rw [Param.jTrace, jTraceOf]
  split
  · exact j_int _
  · exact ⟨0, by simp⟩

lemma j_add : (P+Q).jTrace v = P.jTrace v + Q.jTrace v := by
  unfold Param.jTrace jTraceOf
  split <;> simp [Param.locInf]

lemma j_mul : (P*Q).jTrace v = P.jTrace v * Q.jTrace v := by
  unfold Param.jTrace jTraceOf
  split <;> simp [Param.locInf]

lemma j_dual (h : P.Unitary) : P.dual.jTrace v = P.jTrace v := by
  unfold Param.jTrace jTraceOf
  split
  · rw [Param.locInf, ← Param.dual_comp, Param.char_dual, (h.comp _).char_inv]
    obtain ⟨n, hn⟩ := j_int (P.locInf v)
    rw [hn, map_intCast]
  · rfl

end

lemma imag_complex (h : ImagQuad F) (v : InfinitePlace F) : v.IsComplex :=
  have := h.2; IsTotallyComplex.isComplex v

lemma imag_mult (h : ImagQuad F) (v : InfinitePlace F) : v.mult = 2 :=
  InfinitePlace.mult_isComplex ⟨v, imag_complex h v⟩

lemma imag_unique (h : ImagQuad F) : Subsingleton (InfinitePlace F) := by
  have := InfinitePlace.sum_mult_eq (K := F)
  simp [imag_mult h, h.1] at this
  exact Fintype.card_le_one_iff_subsingleton.mp (by omega)


private lemma shifts_unique [Subsingleton (InfinitePlace F)] (P : Param (ZF K e))
    (v : InfinitePlace F) : shifts P = (P.locInf v).shifts :=
  Finset.sum_eq_single_of_mem v (Finset.mem_univ v)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim)

lemma score_imag (h : ImagQuad F) (P : Param (ZF K e)) (σ : F →+* ℂ) :
    score P = tally (P.archWeights σ) angleGap := by
  have := imag_unique h
  let v := InfinitePlace.mk σ
  rw [score, shifts_unique P v, h.1, complex_score _ (archExtension σ)
    (v.absDegree_comp.trans (imag_mult h v)), Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num)]
  rfl

lemma score_rat {e : ClosureHom ℚ ℚ} (P : Param (ZF K e))
    (hr : P.HasRadial 0) (σ : ℚ →+* ℂ) (v : InfinitePlace ℚ) :
    score P = tally (P.archWeights σ) angleGap - gap 1 * (P.jTrace v).re := by
  obtain rfl : v = InfinitePlace.mk σ := Subsingleton.elim ..
  let v := InfinitePlace.mk σ
  have hv := IsTotallyReal.isReal v
  rw [score, shifts_unique P v, Module.finrank_self, Nat.cast_one, div_one,
    Param.jTrace, jTraceOf, ite_eq_left hv]
  exact real_score _ (archExtension σ)
    (v.absDegree_comp.trans (InfinitePlace.mult_isReal ⟨_, hv⟩))
    (fun a ha => by simpa using hr σ a ha)

lemma angle_tensor [ArchAPI K] (P Q : Param (ZF K e)) (σ : F →+* ℂ) :
    tally ((P * Q.dual).archWeights σ) angleGap =
      angleCost (P.archWeights σ) (Q.archWeights σ) := by
  simp only [angleCost, sub_eq_add_neg, Param.archWeights_mul, Param.archWeights_dual,
    tally_bind, tally_map]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
