module

public import OAI.NumberTheory.Langlands.Search.Receipt
public import OAI.NumberTheory.Langlands.LMS.DyadicMix
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Gaussian tuple score law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open EN LMS ProbabilityTheory

variable {Λ : ℝ} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

variable {S : Type} [CompleteLattice S] [Ranked S] [CutOK S]
variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {D : LMS.ArithSetup C V} {A : Row C}

namespace Receipt

open scoped Classical in
/-- Arbitrary fallback for trying to use a score as an L² score. -/
def ltwo (x : Score L) : Score2 L :=
  if h : x.L2 then ⟨x, h⟩ else 0

theorem ltwo_val {x : Score L} (hx : x.L2) : (ltwo x).toScore = x := by
  rw [ltwo, dite_eq_left hx]

theorem ltwo_toScore (x : Score2 L) : ltwo x.toScore = x := by
  rw [ltwo, dite_eq_left x.l2]

omit [CutOK L] [CutOK S] in
theorem lift_of_extends {H : Score L → Score S} (h : ExtendsLift Λ H 1) :
    IsGLift Λ H := by
  obtain ⟨h', p, e⟩ := h
  have eq (x y : Score L) : tuplePair (fun _ : Fin 1 => x) (fun _ => y) = x.pair y := by
    simp [tuplePair]
  refine ⟨p.pos, p.den_pos, p.den_one, fun hx => ?_, fun hx hy => ?_⟩
  · rw [← e _ hx, p.law (fun _ => hx), eq]
  · rw [← e _ hx, ← e _ hy, p.pair (fun _ => hx) (fun _ => hy), eq]


theorem extends_of_mix {E : Degree S} {f : D.G A → Score2 S}
    (r : Receipt D E f) (hΛ : 0 < Λ) (hL : 0 < den L)
    {X : Type} [MetricSpace X] [Zero X]
    (d : Score2 L → X) (hd : Isometry d) (hz : d 0 = 0)
    (g : X → D.G A) (hg : g 0 = 0)
    {k} (hm : DyadicMix ((den L * Λ ^ 2)⁻¹) g k) :
    ExtendsLift Λ (fun x => (f (g (d (ltwo x)))).toScore) (2^k) := by
  obtain ⟨m, diag, spec, gauss⟩ := hm
  let M (F : Fin (2^k) → Score2 L) := m (fun i => d (F i))
  have dist' (F G) : dist (M F) (M G) ^ 2 =
      (den L * Λ ^ 2)⁻¹ * ((∑ i, dist (F i) (G i) ^ 2) / 2^k) := by
    simp only [M, spec, hd.dist_eq]
  have zero' : M (fun _ => 0) = 0 := by simp only [M, hz, diag, hg]
  have pair (F G) : pairing (M F) (M G) =
      tuplePair (fun i => (F i).toScore) (fun i => (G i).toScore) / (den L * Λ ^ 2) := by
    simp only [tuplePair, ← Score2.pairing_eq, pairing]
    rw [← zero']
    simp only [dist', ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    ring
  let m' (F : Fin (2^k) → Score L) := M (fun i => ltwo (F i))
  have pair' (F G : Fin (2^k) → Score L) (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
      pairing (m' F) (m' G) = tuplePair F G / (den L * Λ ^ 2) := by
    simp only [m', pair, ltwo_val (hF _), ltwo_val (hG _)]
  refine ⟨fun F => (f (m' F)).toScore, ⟨hΛ, hL, r.mass, ?_, ?_⟩, ?_⟩
  · intro F hF
    rw [r.law, ← pair' F F hF hF, pairing_self]
    exact gauss _
  · intro F G hF hG
    rw [r.pair, pair' F G hF hG]
  · intro F _
    simp only [m', M, diag]

end Receipt
end OAI.NumberTheory.Langlands.Search
