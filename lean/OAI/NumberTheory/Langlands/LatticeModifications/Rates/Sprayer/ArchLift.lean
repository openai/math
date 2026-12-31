module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.CastSpray
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.SprayBounds
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic
import OAI.NumberTheory.Langlands.FinLaw.Map

/-!
# The arch gate for a coarse packet

Lift the preset pattern gates to the message-and-mark data used by
compression. This is a `Buoy` certificate with explicit losses (assuming
ordinary numerical tolerances).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer

open Matrix Real Compression Glaze
open scoped Matrix.Norms.Operator BigOperators

variable {ρ ι : Type} [Fintype ι] [Fintype ρ]
  (S : Sprayer ρ ι)

abbrev fineMsg (i) := Ink.msg S.t ι S.s (S.level i)
abbrev post := Msg.pi S.fineMsg
abbrev envelope := Lab.fpi (fun _ : ρ => S.label)

local notation "R" => (Sigma (fun _ : ρ => ι))

lemma scaled_le {x : V R} {r : ℝ} (hr : 0 ≤ r) :
    ‖scaled S.post.σ x‖ ≤ r ↔
      ∀ i, ‖uncurryV.symm x i‖ / S.blur i ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr, Sigma.forall]
  refine forall_congr' fun i => ?_
  rw [div_le_iff₀ (S.blur_pos i), pi_norm_le_iff_of_nonneg
    (mul_nonneg hr (S.blur_pos i).le)]
  refine forall_congr' fun j => ?_
  change ‖x ⟨i,j⟩ / S.blur i‖ ≤ r ↔ ‖x ⟨i,j⟩‖ ≤ r * S.blur i
  rw [norm_div, Real.norm_of_nonneg (S.blur_pos i).le, div_le_iff₀ (S.blur_pos i)]

lemma clip_scaled (x : V R) :
    min 1 (‖scaled S.post.σ x‖) ≤ ∑ i, min 1 (‖uncurryV.symm x i‖ / S.blur i) := by
  let a i := ‖uncurryV.symm x i‖ / S.blur i
  let r := ∑ i, min 1 (a i)
  change _ ≤ r
  rcases le_or_gt 1 r with h | h
  · exact min_le_of_left_le h
  have ha i : 0 ≤ min 1 (a i) := le_min zero_le_one (div_nonneg (norm_nonneg _) (S.blur_pos i).le)
  apply min_le_of_right_le
  refine (S.scaled_le (r := r) (Finset.sum_nonneg (fun i _ => ha i))).mpr fun i => ?_
  have hai : min 1 (a i) ≤ r := Finset.single_le_sum (f := fun i => min 1 (a i)) (fun j _ => ha j)
    (Finset.mem_univ i)
  exact (min_le_iff.mp hai).resolve_left h.not_ge

variable {S}

abbrev Pattern.lift (P : S.Pattern) : V R ≃ₗ[ℝ] V R :=
  (uncurryV.symm.trans P.lin).trans uncurryV

abbrev Pattern.gate (P : S.Pattern) : Lab.Gate S.envelope S.envelope :=
  ⟨P.spray, True.intro⟩

lemma Pattern.lift_near (P : S.Pattern)
    (hs : 1 ≤ S.s) {U r : ℝ}
    (hU : ∀ i j, ‖P.F i j‖ ≤ U)
    (hr : 0 ≤ r) (h : S.spill U ≤ r) :
    NearId S.post.σ P.lift r := by
  intro x
  have hn := norm_nonneg (scaled S.post.σ x)
  refine (S.scaled_le (mul_nonneg hr hn)).mpr fun i => ?_
  exact (P.near_id hs hU hn (x := uncurryV.symm x) (fun j =>
    (div_le_iff₀' (S.blur_pos j)).mp ((S.scaled_le hn).mp le_rfl j)) i).trans
      (mul_le_mul_of_nonneg_right h hn)

private lemma unif_exp {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (FinLaw.unif X).expect f = 𝔼 x, f x := by
  rw [FinLaw.expect_unif, Nat.card_eq_fintype_card, Finset.expect_eq_sum_div_card]
  rw [Finset.card_univ, div_eq_inv_mul]

private lemma clipped_sum {X : Type} [Fintype X] [Nonempty X]
    (S : Sprayer ρ ι) (a : X → V R) (b : X → ρ → V ι) (c : ℝ)
    (e : ∀ x i, uncurryV.symm (a x) i = b x i)
    (h : ∀ i, (𝔼 x, min 1 (‖b x i‖ / S.blur i)) ≤ c) :
    (FinLaw.unif X).expect (fun x => min 1 (‖scaled S.post.σ (a x)‖)) ≤ Fintype.card ρ * c := by
  rw [unif_exp]
  refine (Finset.expect_le_expect (fun x _ => S.clip_scaled (a x))).trans ?_
  simp_rw [e, Finset.expect_sum_comm]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

lemma Pattern.lift_mist [DecidableEq ρ] (P Q : S.Pattern)
    (hs : 1 ≤ S.s) {U δ : ℝ}
    (hU : ∀ i j, ‖P.F i j‖ ≤ U)
    (hδ : ∀ i j, ‖Q.F i j - P.F i j‖ ≤ δ) :
    mist S.post Q.lift P.gate ≤ Fintype.card ρ * (S.perturb δ + S.cost U) := by
  let : Fintype S.label := finiteLabel _
  exact clipped_sum (X := ρ → S.label) S
    (fun x => Q.lift (S.post.m x).1 - (S.post.m (P.gate x)).1)
    (fun x i => Q.lin (S.points x) i - S.points (P.spray x) i)
    _ (fun _ _ => rfl) (P.actual_cost Q hs hU hδ)

variable (S)

/-- Quantitative hypothesis only on resolution and packet size. -/
structure Dry (δ : ℝ) : Prop where
  big : 1 ≤ S.s
  room : ∃ r ∈ Set.Icc 0 ((1:ℝ)/2),
    S.spill (exp (-100*S.s) + pot S.s 0.010) ≤ r ∧
    Fintype.card ρ * (S.perturb (exp (-100*S.s)) + S.cost (pot S.s 0.010)) ≤ r ∧
    seep (dimCost R) (log (Nat.card S.envelope)) r ≤ δ

abbrev gate (B : Matrix ρ ρ ℚ) (F : Sheet.Swatch ρ ι) := (S.stencil B F).gate

variable [DecidableEq ι] {p : Nat.Primes}
  {v : ρ → Sheet p ι} {B : Matrix ρ ρ ℚ} {F : Sheet.Swatch ρ ι}

lemma align (h : Sheet.Wet v S.level B) :
    Aligned (Mark.pi (fun i => (v i).mark)) (S.actual B v).lift h.digit := by
  let un := (ML.combineEquiv (fun i => (v i).mark.J)).symm
  let postJ := Mark.pi fun i => (v i).mark
  let l : postJ.J ≃+ postJ.J := un.trans (h.lattice.trans un.symm)
  have cancel x : un (l x) = h.lattice (un x) := un.apply_symm_apply _
  refine ⟨l, fun x => Prod.ext ?_ (Subsingleton.elim ..), fun x => ?_⟩
  · apply uncurryV.symm.injective
    change (fun i => (un (l x) i).val.1) =
      (S.actual B v).lin (fun i => (un x i).val.1)
    rw [cancel]
    exact (S.actual_lattice _ _ h _).symm
  · funext i
    change (v i).mark.digit (un (l x) i) =
      h.digit (fun j => (v j).mark.digit (un x j)) i
    rw [cancel]
    exact h.compat (un x) i

lemma Dry.buoy [DecidableEq ρ] {δ : ℝ} (ok : S.Dry δ)
    (ready : Sheet.Ready v S.s B F) (h : Sheet.Wet v S.level B) :
    Buoy S.post (Mark.pi (fun i => (v i).mark)) (S.gate B F) h.digit δ := by
  obtain ⟨r,h1,h2,h3,h4⟩ := ok.room
  exact ⟨_,r, S.align h, h1, (S.actual B v).lift_near ok.big (actual_size ready) h1.1 h2,
    ((S.stencil B F).lift_mist (S.actual B v) ok.big
      (stencil_size ready) (stencil_near ready)).trans h3, h4⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer
