module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Finite
public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Separator

import OAI.NumberTheory.Transcendence.Exponential.Transfer.Grid
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Specialization of the sheet hypothesis

The set of good base points depends on the embedding through finitely
many coefficients. And it is open after relaxing the accuracy slightly,
by properness for the monic equation. Thus we can use grid specialization.
We produce, Zariski densely, points of bounded height where for every
sheet a sufficiently frequent archimedean approximation holds.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

open Chart MvPolynomial Arith Metric
open scoped Topology

namespace Sheets

abbrev EmbC := qbar →+* ℂ

variable {α β γ : Type}

def FV (f : EmbC → α) : Prop := (Set.range f).Finite

lemma FV.map {f : EmbC → α} (h : FV f) (g : α → β) : FV fun σ => g (f σ) :=
  (h.image g).subset (by rintro _ ⟨_, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩)

lemma FV.map₂ {f : EmbC → α} {g : EmbC → β} (hf : FV f) (hg : FV g) (k : α → β → γ) :
    FV fun σ => k (f σ) (g σ) :=
  (hf.image2 k hg).subset (by rintro _ ⟨_, rfl⟩; exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)

lemma FV.pi [Finite α] {f : α → EmbC → β} (h : ∀ i, FV (f i)) : FV fun σ i => f i σ :=
  (Set.Finite.pi h).subset (by rintro _ ⟨_, rfl⟩ i _; exact ⟨_, rfl⟩)

lemma fv_apply (x : qbar) : FV fun σ => σ x := by
  have h := (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) x)).map (algebraMap ℚ ℂ)
  apply (Polynomial.finite_setOfPred_isRoot h.ne_zero).subset
  rintro _ ⟨σ, rfl⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] using
    (minpoly.aeval_algHom ℚ (σ.toRatAlgHom) x)


lemma fv_eval (p : MvPolynomial α qbar) : FV fun σ a => eval₂ σ a p := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    simp only [eval₂_C]
    exact (fv_apply x).map (fun z _ => z)
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.map₂ hq (fun f g a => f a + g a)
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    exact hp.map (fun f a => f a * a i)

variable (C : Chart)

lemma fv_fiber : FV (C.fiber (L := ℂ)) := by
  unfold fiber
  induction C.F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add]
    exact hp.map₂ hq (fun f g a => f a + g a)
  | monomial i p =>
    simp only [Polynomial.map_monomial]
    exact (fv_eval p).map (fun f a => Polynomial.monomial i (f a))

variable (X : Target) (B g A : ℝ) (G : X.Index → MvPolynomial (Fin C.n) qbar)

def good (σ : EmbC) : Set (Fin C.base → ℂ) :=
  {a | eval₂ σ a C.d ≠ 0 ∧ ∀ b, (C.fiber σ a).IsRoot b →
    ∃ U, Ticket X B (X.cost - g) U ∧ Close A (C.tensor σ a b G) U}


lemma fv_good : FV (good C X B g A G) := by
  have hi : FV (C.inputs (L := ℂ)) :=
    (fv_eval C.d).map (fun d a b => Sum.elim a ![b, (d a)⁻¹])
  have hv : FV (C.values (L := ℂ)) :=
    hi.map₂ (FV.pi fun i => fv_eval (C.coords i)) (fun v f a b i => f i (v a b))
  have ht : FV (fun σ a b => C.tensor σ a b G) :=
    hv.map₂ (FV.pi fun i => fv_eval (G i)) (fun v f a b i => f i (v a b))
  exact ((fv_eval C.d).map₂ (fv_fiber C) Prod.mk).map₂ ht (fun df t =>
    {a | df.1 a ≠ 0 ∧ ∀ b, (df.2 a).IsRoot b →
      ∃ U, Ticket X B (X.cost - g) U ∧ Close A (t a b) U})

variable (σ : EmbC)

lemma cont_eval (p : MvPolynomial α qbar) : Continuous (fun a => eval₂ σ a p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [continuous_const]
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p i hp => simpa using! hp.mul (continuous_apply i)

lemma cont_fiber : Continuous (fun x : (Fin C.base → ℂ) × ℂ =>
    (C.fiber σ x.1).eval x.2) := by
  unfold fiber
  induction C.F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial i p =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
    exact ((cont_eval σ p).comp continuous_fst).mul (continuous_snd.pow i)


lemma cont_bound : Continuous (fun a => (C.fiber σ a).cauchyBound) := by
  unfold fiber Polynomial.cauchyBound
  simp only [C.monic.natDegree_map, (C.monic.map _).leadingCoeff, nnnorm_one,
    div_one, Polynomial.coeff_map]
  exact (Continuous.finset_sup_apply fun i _ => (cont_eval σ (C.F.coeff i)).nnnorm).add
    continuous_const

lemma cont_tensor (a : Fin C.base → ℂ) (b : ℂ) (hd : eval₂ σ a C.d ≠ 0)
    (i : X.Index) :
    ContinuousAt (fun x : (Fin C.base → ℂ) × ℂ => C.tensor σ x.1 x.2 G i) (a, b) := by
  have hi : ContinuousAt (fun x => C.inputs σ x.1 x.2) (a, b) := by
    apply continuousAt_pi.mpr
    rintro (j | j)
    · exact ((continuous_apply j).comp continuous_fst).continuousAt
    · fin_cases j
      · exact continuous_snd.continuousAt
      · exact ((cont_eval σ C.d).comp continuous_fst).continuousAt.inv₀ hd
  have hv : ContinuousAt (fun x => C.values σ x.1 x.2) (a, b) :=
    continuousAt_pi.mpr fun j => (cont_eval σ (C.coords j)).continuousAt.comp hi
  exact (cont_eval σ (G i)).continuousAt.comp hv


lemma interior_good {A' : ℝ} (hA : A' < A) :
    good C X B g A G σ ⊆ interior (good C X B g A' G σ) := by
  rintro a ⟨hd, ha⟩
  obtain ⟨r, hr⟩ := exists_gt (C.fiber σ a).cauchyBound
  let K := closedBall (0 : ℂ) r
  have tube : ∀ᶠ z in 𝓝 a, ∀ b ∈ K, (C.fiber σ z).IsRoot b →
      ∃ U, Ticket X B (X.cost - g) U ∧ Close A' (C.tensor σ z b G) U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro b _
    by_cases hb : (C.fiber σ a).IsRoot b
    · obtain ⟨U, ht, hU⟩ := ha b hb
      have : ∀ᶠ x in 𝓝 (a,b), Close A' (C.tensor σ x.1 x.2 G) U := by
        unfold Close
        apply eventually_all.mpr
        intro i
        apply ((cont_tensor C X G σ a b hd i).sub (continuousAt_const (y := U i))).norm.eventually
          (ge_mem_nhds (a := 2 ^ (-A')) ?_)
        exact (hU i).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
          (neg_lt_neg hA))
      filter_upwards [this] with x hx _ using ⟨U, ht, hx⟩
    · filter_upwards [((cont_fiber C σ).continuousAt (x := (a,b))).eventually_ne hb] with
        x hx hb' using (hx hb').elim
  rw [mem_interior_iff_mem_nhds, ← eventually_mem_set]

  filter_upwards [tube, (cont_eval σ C.d).continuousAt.eventually_ne hd,
    (cont_bound C σ).continuousAt.eventually (ge_mem_nhds hr)] with z ht hz hbound
  refine ⟨hz, fun b hb => ht b ?_ hb⟩
  rw [show K = _ from rfl, mem_closedBall, dist_zero_right]
  exact_mod_cast (hb.norm_lt_cauchyBound (C.monic.map _).ne_zero).le.trans hbound

local notation "IdQ" => RingHom.id qbar

lemma natural (a : α → qbar) (p : MvPolynomial α qbar) :
    σ (eval₂ IdQ a p) = eval₂ σ (σ ∘ a) p := by
  rw [eval₂_comp_left, RingHom.comp_id]

lemma natural_tensor (a : Fin C.base → qbar) (b : qbar) :
    σ ∘ C.tensor IdQ a b G = C.tensor σ (σ ∘ a) (σ b) G := by
  have hi : σ ∘ C.inputs IdQ a b = C.inputs σ (σ ∘ a) (σ b) := by
    funext j
    rcases j with i | i
    · rfl
    · fin_cases i
      · rfl
      · change σ (eval₂ IdQ a C.d)⁻¹ = (eval₂ σ _ _)⁻¹
        rw [map_inv₀, natural]
  have hv : σ ∘ C.values IdQ a b = C.values σ (σ ∘ a) (σ b) := by
    funext j
    rw [Function.comp_apply, values, natural, hi]
    rfl
  funext i
  rw [Function.comp_apply, tensor, natural, hv]
  rfl

lemma root_image {a : Fin C.base → qbar} {b} (hb : (C.fiber IdQ a).IsRoot b) :
    (C.fiber σ (σ ∘ a)).IsRoot (σ b) := by
  have : C.fiber σ (σ ∘ a) = (C.fiber IdQ a).map σ := by
    rw [fiber, fiber, Polynomial.map_map,
      show σ.comp (eval₂Hom IdQ a) = eval₂Hom σ (σ ∘ a)
        from RingHom.ext (fun p => natural σ a p)]
  rw [this]
  exact hb.map

lemma witness {ρ : ℝ} {p : EmbC → Prop} (hρ : 0 < ρ) (h : Many none ρ p) : ∃ σ, p σ := by
  by_contra! hnone
  simp [Many, hnone] at h
  exact hρ.not_ge (h.trans_eq (Emb.localMean_const 0))

/-- The uniformly dense specialization set. -/
@[expose] public def Points (ρ H : ℝ) : Set (Fin C.base → qbar) :=
  {a | eval a C.d ≠ 0 ∧ affineHeight a ≤ H ∧ ∀ b, (C.fiber IdQ a).IsRoot b →
    Many none ρ fun τ => ∃ U, Ticket X B (X.cost - g) U ∧
      Close A (τ ∘ C.tensor IdQ a b G) U}

@[expose] public def Dense {ι : Type} (S : Set (ι → qbar)) : Prop :=
  ∀ P : MvPolynomial ι qbar, (∀ a ∈ S, eval a P = 0) → P = 0

@[expose] public def Law (C : Chart) (R δ ρ H : ℝ) : Prop :=
  ∀ X B g A G, GoodSheets C R δ X B g A G → ∀ A', A' < A →
    Dense (Points C X B g A' G ρ H)

public theorem law (R : ℝ) {δ} (hδ : 0 < δ) : ∃ ρ H, 0 < ρ ∧ Law C R δ ρ H := by
  obtain ⟨ρ, H, hρ, hs⟩ := Grid.specialize C.base R hδ
  refine ⟨ρ, H, hρ, ?_⟩
  intro X B g A G h A' hA P hp
  refine hs _ (fv_good C X B g A' G) ?_ _ ?_
  · intro σ
    obtain ⟨E, hm, hv, he⟩ := h σ
    refine ⟨E, hm, hv, ?_⟩
    intro z hz
    obtain ⟨hR, hd, hgood⟩ := he z hz
    exact ⟨hR, interior_good C X B g A G σ hA ⟨hd, fun b hb => hgood b ⟨hb, hd⟩⟩⟩
  · intro a ha hm
    obtain ⟨σ, hσ⟩ := witness hρ hm
    refine hp a ⟨?_, ha, ?_⟩
    · intro hz
      apply hσ.1
      rw [← natural, show eval₂ IdQ a C.d = 0 from hz, map_zero]
    · intro b hb
      refine hm.mono le_rfl fun τ hτ => ?_
      rw [natural_tensor (σ := τ)]
      exact hτ.2 _ (root_image C τ hb)

end Sheets
end OAI.NumberTheory.Transcendence.Exponential.Transfer
