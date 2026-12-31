module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.InkUtils

/-!
# Averaging step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

namespace Dial
variable (d : Dial T G U W)
variable (q : Leaf T B Y) (s : B → G)
variable (Q O : BS Y) (F : BS W)

def ringlet : BS (Y ⊗ᵣ W) := (Q ⊗ₛ F).mid (d.tug F q s Q)

def wrapUp : BS (Y ⊗ᵣ W) := d.ringlet q s Q F + (O ⊗ₛ 0)

variable (p : Leaf T A X) (t : A → G)

lemma pitch_wrapUp (r) :
    (d.pad q).pitch (d.wrapUp q s Q O F) p t r ≤ d.pitch F p t r := by
  rw [wrapUp]
  apply (pitch_pad_add ..).trans
  rw [ringlet]
  apply (pitch_mid ..).trans
  rw [tug, pitch_turn, pitch_pad]
  linarith

lemma clean_wrapUp (hq : Q.Clean) (ho : O.Clean) (hf : F.Clean) :
    (d.wrapUp q s Q O F).Clean :=
  ((hq.tensor hf).mid ((hq.tensor hf).mv _)).add (ho.tensor clean_zero)

lemma wrapUp_mono {F H : BS W} (h : F ≤ H) :
    d.wrapUp q s Q O F ≤ d.wrapUp q s Q O H :=
  add_le_add (mix_le (tensor_mono le_rfl h)
    (mv_mono _ (tensor_mono le_rfl h)) _) le_rfl

variable (hop : Q + O = 0) (hq : (Q ⊗ₛ 0).mv (d.lever q s) = Q ⊗ₛ 0)
include hop hq

lemma wrapUp_cash (a) : d.wrapUp q s Q O (cash a) = cash a := by
  rw [wrapUp, ringlet, tug, tensor_cash, mv_addConst, hq, mid_self, addConst_add,
      ← add_tensor, hop, add_zero, tensor_zero_zero, zero_addConst]

lemma capped_wrapUp (h : F.Capped 1) : (d.wrapUp q s Q O F).Capped 1 := by
  rw [capped_iff] at *
  rw [← d.wrapUp_cash q s Q O hop hq, ← d.wrapUp_cash q s Q O hop hq 1]
  exact ⟨d.wrapUp_mono _ _ _ _ h.1, d.wrapUp_mono _ _ _ _ h.2⟩

lemma wrapUp_drop :
    (d.wrapUp q s Q O F).sq ≤ F.sq - ((Q ⊗ₛ F).d (d.tug F q s Q))^2 / 4 := by
  have h1 := d_add (d.ringlet q s Q F) (Q ⊗ₛ 0) (O ⊗ₛ 0)
  rw [← add_tensor, hop, add_zero, tensor_zero_zero] at h1
  rw [← d_zero_sq]
  apply (pow_le_pow_left₀ (d_nonneg ..) h1 2).trans
  rw [ringlet]
  apply (d_mid_sq ..).trans
  rw [d_tensR, tug, ← hq, d_mv, d_tensR, d_zero_sq]
  linarith

omit hq
variable (P : BS X) (H : BS W)

lemma wrapUp_tug :
    (P ⊗ₛ d.wrapUp q s Q O F).d ((d.pad q).tug (0 ⊗ₛ H) p t P) ≤
    ((P ⊗ₛ Q ⊗ₛ F).mid (P ⊗ₛ d.tug F q s Q)).d
      ((d.pad q).tug (Q ⊗ₛ H) p t P) := by
  have h := d_add (P ⊗ₛ d.ringlet q s Q F)
    ((d.pad q).tug (Q ⊗ₛ H) p t P) (0 ⊗ₛ O ⊗ₛ 0)
  rw [tug_pad_cancel (ho := hop), ← add_tensor, add_zero] at h
  rw [tensor_mid, mid_self]
  exact h

omit hop
variable [Finite B] [Nonempty B] [Finite D] [Nonempty D]

variable {d Q O F H} {i : Ink T} [i.Good] {a : ℝ} {g : B → D}

private lemma edge [Finite A] [Nonempty A] [Finite C] [Nonempty C] {f : A → C}
    (h : d.Guard i F H a) (hf : Fair f) (hg : Fair g)
    (t' : C → G) (s' : D → G) :
    (P ⊗ₛ Q ⊗ₛ F).d (((d.pad q).tug (Q ⊗ₛ H) p (t' ∘ f) P).mv
      ((d.lever q (s' ∘ g)).before X)) ≤
      (a + 2*i.err q g Q) + 2*i.err p f P := by
  rw [tug_join, ← mv_assoc P Q F, d_mv]
  apply (h (p ⊗ₚ q) (hf.prod hg) (fun cd => t' cd.1 * s' cd.2) (P ⊗ₛ Q)).trans
  linarith [i.err_tensor p q P Q hf hg]

private lemma mid_bound (R S Z : BS (X ⊗ᵣ Y ⊗ᵣ W)) {b : ℝ} (hr : R.d Z ≤ b) (hs : S.d Z ≤ b) :
    (R.mid S).d Z ≤ b := by
  apply (sq_le_sq₀ (d_nonneg ..) ((d_nonneg ..).trans hr)).mp
  linarith [pow_le_pow_left₀ (d_nonneg ..) hr 2, pow_le_pow_left₀ (d_nonneg ..) hs 2,
    d_mid_sq R S Z, sq_nonneg (R.d S)]

lemma Guard.wrap (h : d.Guard i F H a) (hop : Q + O = 0) (hg : Fair g) (s' : D → G) :
    (d.pad q).Guard i (d.wrapUp q (s' ∘ g) Q O F) (0 ⊗ₛ H)
      (a + 2*i.err q g Q) := by
  intro A C _ _ _ _ X p f hf t' P
  apply (wrapUp_tug (hop := hop) ..).trans
  apply mid_bound
  · have := edge (Q := Q) q p P h hf hg t' (fun _ => 1)
    rw [show d.lever q ((fun _ => 1) ∘ g) = Link.refl _ from lever_one ..,
        show (Link.refl (Y ⊗ᵣ W)).before X = Link.refl _ by cable, mv_refl] at this
    exact this
  · have := edge (Q := Q) q p P h hf hg t' (fun b => (s' b)⁻¹)
    rw [show d.lever q ((fun b => (s' b)⁻¹) ∘ g) = (d.lever q (s' ∘ g)).symm
      from d.lever_inv q (s' ∘ g)] at this
    rw [← d_mv _ _ ((d.lever q (s' ∘ g)).symm.before X), mv_before, tug,
        mv_symm]
    exact this
end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
