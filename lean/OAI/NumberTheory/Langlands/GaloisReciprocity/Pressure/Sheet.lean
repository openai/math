module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Ledger
import OAI.NumberTheory.Langlands.Prism.LossStep
import OAI.NumberTheory.Langlands.RectReads

/-!
# Actual cuts and charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open _root_.Finset _root_.MeasureTheory
open scoped Classical BigOperators

variable {I : Type} [Fintype I]

namespace Arena

open Langlands

variable (a : Arena)

def left (x : I → a.A) (i : I) := a.I.left (x i)

lemma rank_left (x : I → a.A) :
    rk (⨆ i, a.left x i) = rk (⨆ i, x i) := by
  let r := a.I.reader (Score.constant (L := a.B) 0).grid
  have : IsProbabilityMeasure r.law := a.prob _
  have h := (RectReader.reads_iSup (fun i => r.reads_left (x i))).rk_eq
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

lemma add_left (x : I → a.A) (w : PosReal) :
    rk (a.D.added w (a.left x)) = rk (a.H.added w x) := by
  let S : Score a.B := Score.constant 0
  have : IsProbabilityMeasure (a.single S w).law := a.prob _
  have h := (RectReader.reads_iSup (fun i => a.reads_single (S := S)
    (RectReader.reads_left _ (x i)) w)).rk_eq
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

lemma deficit_left (x : I → a.A) (w : PosReal) :
    a.D.deficit w (a.left x) = a.H.deficit w x := by
  rw [Prism.deficit,a.add_left,a.rank_left,Prism.deficit]

lemma loss_left (x : I → a.A) :
    a.D.loss (a.left x) = a.H.loss x := by
  simp_rw [Prism.loss,a.deficit_left]



lemma proper_left {x : I → a.A} (hx : a.H.Proper x) : a.D.Proper (a.left x) := by
  refine ⟨iSupIndep_of_sum_le ?_,?_⟩
  · rw [a.rank_left,hx.indep.rk_iSup]
    simp [left,a.unit]
  · simpa only [Prism.FiniteLoss,a.deficit_left] using hx.finiteLoss

def wind (x : ℝ → a.A) (S : Score a.B) := ⨆ t, a.I.rect (x t) (S.ge t)

lemma reads_wind {x : ℝ → a.A} (hx : Monotone x) (S : Score a.B) :
    (a.I.reader S.grid).Reads x (a.wind x S) := by
  have eq : a.wind x S = ⨆ t, (a.I.reader S.grid).rect (x t) (Set.Ici t) :=
    iSup_congr fun t => congrArg _ (S.cut_grid_Ici t).symm
  rw [eq]
  exact RectReader.reads_slit _ measurable_id monotone_id hx

lemma stable {x : I → a.A} (hx : a.H.Proper x) {y : I → a.C}
    (hy : y ≤ a.left x) {w : PosReal} (hw : a.H.deficit w x = a.H.loss x) :
    a.D.Proper y ∧ a.D.deficit w y = a.D.loss y :=
  ⟨(a.proper_left hx).mono hy, (a.proper_left hx).deficit_eq hy (by
    rw [a.deficit_left,a.loss_left,hw])⟩

end Arena

variable {p : Nat.Primes} {F : GField} {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]

namespace Port

variable (P : Port p F ι W) (c : I → BillLeaf F ι W) (l : ℝ)

def rails (z : ℝ) (i : I) := P.slot ((c i).leg l z)


def sheet (θ : ℝ) (f : ℝ → ℝ) (i : I) :=
  P.a.wind (fun t => P.rails c l (θ + f t) i) (P.ink (c i).tag)

def charge (θ : ℝ) (f : ℝ → ℝ) := P.a.D.loss (P.sheet c l θ f)

omit [Fintype I] in
lemma sheet_zero (θ : ℝ) :
    P.sheet c l θ 0 = P.a.left (P.rails c l θ) := by
  ext i
  simp_rw [sheet,Pi.zero_apply,add_zero]
  exact (P.a.reads_wind monotone_const _).unique (RectReader.reads_left _ _)

lemma charge_zero (θ : ℝ) :
    P.charge c l θ 0 = P.a.H.loss (P.rails c l θ) := by
  rw [charge,sheet_zero,Arena.loss_left]

variable {P c l} {v : FinPlace F} {r : Rates} (h : P.Safe v c r l)

namespace Safe
include h



lemma monotone : Monotone (P.rails c l) :=
  fun _ _ e i => h.mono ((c i).leg_mono _ (h.pos i).le e)

lemma cuts : P.Cuts c r l (fun k => P.sheet c l (r.round.θ k) r.round.f) := by
  intro k _ i
  exact P.a.reads_wind (fun _ _ e => h.monotone (add_le_add le_rfl (h.fits.mono e)) i) _


lemma sheet_le {θ} {f : ℝ → ℝ} (hf : ∀ t, θ + f t ≤ r.round.Q) :
    P.sheet c l θ f ≤ P.a.left (P.rails c l r.round.Q) := by
  intro i
  unfold sheet Arena.wind
  refine iSup_le fun t => ?_
  exact inf_le_left.trans (OrderHomClass.monotone P.a.I.left (h.monotone (hf t) i))

lemma cap_proper : P.a.H.Proper (P.rails c l r.round.Q) :=
  (h.capture h.tuple).proper

lemma stable {θ} {f : ℝ → ℝ} (hf : ∀ t, θ + f t ≤ r.round.Q)
    {w : PosReal}
    (hw : P.a.H.deficit w (P.rails c l r.round.Q) = P.a.H.loss (P.rails c l r.round.Q)) :
    P.a.D.Proper (P.sheet c l θ f) ∧
    P.a.D.deficit w (P.sheet c l θ f) = P.a.D.loss (P.sheet c l θ f) :=
  P.a.stable h.cap_proper (h.sheet_le hf) hw

lemma scalar {θ} (hz : θ ∈ Set.Icc 0 r.round.Q) :
    ∑ i, (Leaf.entries v c i).scalar r θ = 2 * P.charge c l θ 0 := by
  rw [h.toCombed.scalar h.rules h.toTuned hz.1, charge_zero]
  exact congrArg _ (h.capture (h.tuple_le _ (fun _ => hz.2))).loss.symm


theorem bound (hf : P.Fair v c r l) :
    𝔼 k ∈ r.round.steps, (P.charge c l (r.round.θ k) 0 -
      P.charge c l (r.round.θ k) r.round.f) ≤
      (∑ i, (Leaf.entries v c i).budget r) / 2 := by
  rw [le_div_iff₀' (by norm_num), mul_expect]
  refine le_trans ?_ (hf h.cuts fun k hk => (P.a.proper_left h.cap_proper).mono
    (h.sheet_le (fun t => (h.fits.age k hk t).2)))
  refine expect_le_expect fun k hk => ?_
  rw [mul_sub,h.scalar (h.fits.θ k hk)]
  exact le_rfl

end Safe
end Port
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
