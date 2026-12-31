module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Steps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Tally
public import OAI.NumberTheory.Langlands.ParamArchDefs
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.Param.Unitary

/-! # Local gamma cost -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Probe

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

open ArchBlock
open LocalWeil (j)

def stamp (P : Param (LocalWeil K)) : ℝ :=
  if absDegree K = 1 then (P.char (j K)).re else 0

def fee (P : Param (LocalWeil K)) (t : ℝ) : ℝ :=
  tally P.shifts fun μ => psi (μ + t * Complex.I)

def T (P : Param (LocalWeil K)) (t : ℝ) : ℝ :=
  fee P t / P.dim

variable (P Q : Param (LocalWeil K)) (t : ℝ)

private lemma fee_add : fee (P + Q) t = fee P t + fee Q t := by
  simp [fee, tally_add_left]

private lemma stamp_add : stamp (P+Q) = stamp P + stamp Q := by
  unfold stamp; split <;> simp

private lemma real_j : (P.char (j K)).im = 0 := by
  induction P using Param.arch_induction with
  | zero => simp
  | add _ _ hp hq => simp [hp, hq]
  | block b hd =>
    rw [char_param_j hd]
    cases b with
    | plane => rfl
    | complex => simp [jChar, complexChar, weights]
    | real e _ => fin_cases e <;> simp [jChar, complexChar, weights]

private lemma stamp_mul : stamp (P * Q) = stamp P * stamp Q := by
  unfold stamp
  split <;> simp [real_j]

private lemma stamp_dual (h : P.Unitary) : stamp P.dual = stamp P := by
  unfold stamp
  split
  · rw [Param.char_dual, h.char_inv]
    rfl
  · rfl

private lemma read_fee
    (h : ∀ v ∈ P.weights (archEmb K), v.2 = 0) :
    fee P t = (absDegree K / 2 : ℝ) *
      tally (P.weights (archEmb K)) (fun v => G |(v.1 : ℝ)/2| t) - correction t * stamp P := by
  induction P using Param.arch_induction with
  | zero => simp [fee, stamp]
  | add P Q hp hq =>
    rw [Param.weights_add] at h
    specialize hp fun v hv => h v (Multiset.mem_add.mpr (.inl hv))
    specialize hq fun v hv => h v (Multiset.mem_add.mpr (.inr hv))
    rw [fee_add, stamp_add, hp, hq, Param.weights_add, tally_add_left]
    ring
  | block b hd =>
    rw [Param.weights_param_archEmb hd] at h ⊢
    rw [fee, Param.shifts_param hd, stamp, char_param_j hd, ← hd]
    cases b with
    | real e s =>
      have : s = 0 := h (0,s) (by simp [weights])
      subst s
      fin_cases e <;> simp [degree, shifts, jChar, complexChar, weights, G, correction] <;> ring
    | plane k s =>
      have : s = 0 := h (k.val,s) (by simp [weights])
      subst s
      simp [degree, shifts, jChar, weights, G, abs_div]
      ring
    | complex m s =>
      have : s = 0 := h (m,s) (by simp [weights])
      subst s
      simp [degree, shifts, weights, G, abs_div, ← Int.cast_abs]

def Label (m : Multiset ℤ) : Prop :=
  P.weights (archEmb K) = m.map fun a => (2*a,0)

variable {P Q} {m n : Multiset ℤ}

lemma Label.card (hp : Label P m) : m.card = P.dim := by
  rw [← P.card_weights (archEmb K), hp, Multiset.card_map]

lemma Label.unit (hp : Label P m) : P.Unitary := by
  rw [Param.unitary_iff_weights _ (archEmb K), hp]
  simp

lemma Label.fee_pair (hp : Label P m) (hq : Label Q n) :
    fee (P * Q.dual) t =
      (absDegree K / 2 : ℝ) *
        tally m (fun a => tally n (fun b => G |(a : ℝ)-b| t)) -
      correction t * (stamp P * stamp Q) := by
  rw [read_fee] <;> rw [Param.weights_mul, Param.weights_dual, hp, hq]
  · rw [stamp_mul, stamp_dual Q hq.unit, tally_bind, tally_map]
    congr 2
    apply tally_congr
    intro a _
    rw [tally_map, tally_map, tally_map]
    apply tally_congr
    intro b _
    change G |((2*a + -(2*b) : ℤ) : ℝ) / 2| t = _
    push_cast
    congr 2
    ring
  · simp; exact fun _ _ _ _ _ _ _ h => h.symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
