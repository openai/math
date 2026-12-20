module

public import OAI.NumberTheory.ShaFiniteness.Arch.Paint
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.RankCircuits.MW.StdFinite
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Approximation at infinity

Standard lattice rounding approximates Paint by wet rational operators.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Growth NumberField MW.StdFinite

namespace OAI.NumberTheory.ShaFiniteness.Arch

private lemma round_exists (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ b, ∀ z : InfinitePlace K → ℂ,
      ∃ a : K, IsIntegral ℤ a ∧ ∀ v, ‖z v - v.embedding a‖ ≤ Real.exp b := by
  classical
  let B := mixedEmbedding.latticeBasis K
  refine ⟨∑ i, ‖B i‖, fun z => ?_⟩
  let x : mixedEmbedding.mixedSpace K := (0, fun v => z v.val)
  obtain ⟨a, ha⟩ := (mixedEmbedding.mem_span_latticeBasis K).mp (ZSpan.floor B x).property
  refine ⟨a,a.property,fun v => ?_⟩
  change mixedEmbedding K a = (ZSpan.floor B x).val at ha
  have h := ZSpan.norm_fract_le B x
  rw [ZSpan.fract_apply, ← ha] at h
  refine LE.le.trans ?_ (h.trans (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one)))
  refine le_trans ?_ (norm_snd_le _)
  exact norm_le_pi_norm (x - mixedEmbedding K a).2 ⟨v, IsTotallyComplex.isComplex v⟩

lemma pack {ι : Type*} [Finite ι] [Nonempty ι] {S : Obj} (f : ι → S) :
    ∃ g : fixed ι ⟶ᵢ S, ∀ i, g (std i) = f i := by

  cases nonempty_fintype ι
  obtain ⟨g,hg⟩ := (legal_fin (f ∘ back)).internal
  refine ⟨g,fun i => ?_⟩
  simpa using congrFun hg.symm (std i)


open Paint

variable {D : Script}

@[internal] private def vb (v : Hy (InfinitePlace D.K)) (f : D.R) : HMatrix D.S D.S ℂ :=
  ★[m := f.matrix](m.map v.embedding)

lemma Paint.Rate.good {f : D.R} (hp : f.Pure) (hi : f.Integral) {c : ℝ} (hc : 0 ≤ c)
    (h : Rate (wet D f) c) : f.Good D.n ∧ f.cost D.n ≤ c := by
  obtain ⟨x,hb,e⟩ := h.uniform
  refine Op.Bdd.good ?_ hp.supp hi e hc
  have hb' : ∀ v, Lip (vb v f) x := by
    intro v; obtain ⟨v,rfl⟩ := surj v
    convert hb v using 2
    unfold wet; standardize; rfl
  have hp' := Op.pure_iff.mp hp
  standardize with hp' hb'
  intro i j g v
  by_cases hg : g = 1
  · subst g
    simpa [InfinitePlace.norm_embedding_eq] using hb' (InfinitePlace.mk v) i j
  · simp [hp' i j g hg, Real.exp_nonneg]

lemma fill [IsTotallyComplex D.K] (M : Paint D) :
    ∃ f : D.R, f.Pure ∧ f.Integral ∧ Rate (M - wet D f) 0 := by
  obtain ⟨b,hb⟩ := round_exists D.K
  obtain ⟨P,hP⟩ := pack M
  obtain ⟨m, hi, h⟩ : ∃ m : HMatrix D.S D.S D.K,
      (Op.ofMatrix m : D.R).Integral ∧ ∀ v, Lip (P v - vb v (Op.ofMatrix m)) (std b) := by
    standardize
    choose m mi me using (fun i j => hb (fun v => P v i j))
    refine ⟨Matrix.of m, ?_, ?_⟩
    · classical
      intro i j g
      simp only [Matrix.map_apply, Matrix.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split
      · exact mi ..
      · exact isIntegral_zero
    · intro v i j; simpa using me i j v
  refine ⟨_, Op.pure_ofMatrix m, hi, fun v => ⟨_, ?_, Op.st_std_div (Fits.large D.S) b⟩⟩
  rw [Pi.sub_apply, ← hP]
  convert h (std v) using 3
  unfold wet; standardize; rfl

end OAI.NumberTheory.ShaFiniteness.Arch
