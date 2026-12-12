module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLifts
import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Packet fraction

Suppose specializing via the window yields a single orbit
on a fiber of size e at every embedding. We first count relative
to the specializing field, using the fiber-product description.
This gives e times the absolute degree of the specializing field
many embeddings, conditional on a fixed embedding of E,
with at least the prescribed fraction hitting the request.
We descend to the residue field of the point using uniform
extension counts for embeddings.

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Module

variable {E L Q F T σ : Type}
variable [Field E] [NumberField E] [Field L] [NumberField L] [Field F]

section

variable [Algebra E L]

lemma ncard_comp [CharZero F] [IsAlgClosed F] (s : Set (E →+* F)) :
    ({τ : L →+* F | τ.comp (algebraMap E L) ∈ s}).ncard = s.ncard * finrank E L := by
  classical
  let f (τ : L →+* F) := τ.comp (algebraMap E L)
  let e : (f ⁻¹' s) ≃ Σ i : s, {τ // f τ = i.1} :=
    { toFun := fun τ => ⟨⟨_, τ.prop⟩, τ.1, rfl⟩
      invFun := fun ⟨i,τ,h⟩ => ⟨τ, show f τ ∈ s from h.symm ▸ i.prop⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i,hi⟩, τ, h⟩
        have h' : f τ = i := h
        subst i; rfl }
  change (f ⁻¹' s).ncard = _
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  simp only [f, Arith.Emb.card_fiber_comp, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

variable [CommRing T] [Algebra E T]

lemma Sample.of_point (p : T →ₐ[E] L) :
    ∃ (s : Sample E T) (j : s.L →ₐ[E] L), j.comp s.point = p := by
  let M := Algebra.IsAlgebraic.toIntermediateField p.range
  let p' : T →ₐ[E] M := p.rangeRestrict
  exact ⟨⟨M, p', fun y =>
    let ⟨a,h⟩ := (y.prop : (y : L) ∈ p.range)
    ⟨a, Subtype.ext h⟩⟩, M.val, rfl⟩

variable [CharZero F] [IsAlgClosed F]

lemma Sample.ratio {s : Sample E T} (j : s.L →ₐ[E] L) (emb : E →+* F) (S : Set (T →+* F)) :
    ((s.packet emb S).ncard : ℝ) / finrank E s.L =
      (({τ : L →+* F | τ.comp (algebraMap E L) = emb ∧ τ.comp (j.comp s.point).toRingHom ∈ S}
        ).ncard : ℝ) / finrank E L := by
  let := j.toAlgebra
  have : IsScalarTower E s.L L := .of_algebraMap_eq fun _ => (j.commutes _).symm
  rw [IsScalarTower.algebraMap_eq E s.L L, ← finrank_mul_finrank E s.L L]
  change _ = (({τ : L →+* F | τ.comp (algebraMap s.L L) ∈ s.packet emb S}).ncard : ℝ) / _
  rw [ncard_comp, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (finrank_pos (R := s.L) (M := L)).ne')]

end

variable [CommRing T] [Algebra E T]

/-- Points of a fiber over a given embedding. -/
@[expose] def fiber (i : E →+* F) (coord : σ → T) (z : σ → F) : Set (T →+* F) :=
  {t | t.comp (algebraMap E T) = i ∧ t ∘ coord = z}

variable [Algebra E L] [Field Q] [NumberField Q] [CharZero F] [IsAlgClosed F]
variable {coord : σ → T} {z : σ → Q} {j : Q →+* L} {p : T →ₐ[E] L}

/-- Specialization giving a fiber-product field. -/
structure Full (F : Type) [Field F] (coord : σ → T) (z : σ → Q) (j : Q →+* L)
    (p : T →ₐ[E] L) : Prop where
  eq : p ∘ coord = j ∘ z
  up (τ : Q →+* F) (t : T →+* F) (h : t ∘ coord = τ ∘ z) :
    ∃! φ : L →+* F, φ.comp j = τ ∧ φ.comp p.toRingHom = t
  card (i : E →+* F) (τ : Q →+* F) :
    (fiber i coord (τ ∘ z)).ncard = sheetDegree E coord
  pos : 0 < sheetDegree E coord

namespace Full

variable (h : Full F coord z j p)

include h

omit [NumberField E] [NumberField L] [NumberField Q] [CharZero F] [IsAlgClosed F] in
private lemma ncard (i : E →+* F) (τ : Q →+* F) :
    Nat.card {φ : {φ : L →+* F // φ.comp (algebraMap E L) = i} // φ.1.comp j = τ} =
      sheetDegree E coord := by
  rw [← h.card i τ, ← Nat.card_coe_set_eq]
  let f (φ : L →+* F) := φ.comp p.toRingHom
  have hf (φ) : (f φ).comp (algebraMap E T) = φ.comp (algebraMap E L) :=
    RingHom.ext fun a => congrArg φ (p.commutes a)
  have lift (φ) (hi : (φ : L →+* F).comp (algebraMap E L) = i) (hj : φ.comp j = τ) :
      f φ ∈ fiber i coord (τ ∘ z) := by
    refine ⟨(hf _).trans hi, ?_⟩
    change φ ∘ (p ∘ coord) = _
    rw [h.eq, ← hj]
    rfl
  refine Nat.card_congr (Equiv.ofBijective (fun φ => ⟨_, lift _ φ.1.2 φ.2⟩) ⟨?_, ?_⟩)
  · intro φ ψ heq
    refine Subtype.ext (Subtype.ext ?_)
    exact (h.up τ _ (lift _ ψ.1.2 ψ.2).2).unique
      ⟨φ.2, congrArg Subtype.val heq⟩ ⟨ψ.2, rfl⟩
  · rintro ⟨t, ht, hc⟩
    obtain ⟨φ, hj, rfl⟩ := (h.up τ t hc).exists
    exact ⟨⟨⟨φ, (hf _).symm.trans ht⟩, hj⟩, rfl⟩

lemma degree (i : E →+* F) :
    finrank E L = finrank ℚ Q * sheetDegree E coord := by
  classical
  let f (φ : {φ : L →+* F // φ.comp (algebraMap E L) = i}) := φ.1.comp j
  rw [← Arith.Emb.card_fiber_comp i, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [f, h.ncard, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    NumberField.Embeddings.card]

lemma sample {disk : Set (σ → F)} {H r : ℝ} {a : T}
    (height : 1 + Arith.affineHeight z ≤ H)
    (mass : r * finrank ℚ Q ≤ ({τ : Q →+* F | τ ∘ z ∈ disk}).ncard)
    (avoid : p a ≠ 0) :
    ∃ s : Sample E T, s.Gives disk coord H r ∧ s.point a ≠ 0 := by
  obtain ⟨s, g, hg⟩ := Sample.of_point p
  refine ⟨s, ⟨?_, ?_⟩, fun ha => avoid (by rw [← hg, AlgHom.comp_apply, ha, map_zero])⟩
  · have he : g ∘ s.point ∘ coord = j ∘ z := by rw [← h.eq, ← hg]; rfl
    have ht := congrArg Arith.affineHeight he
    simp only [Function.comp_def, Arith.affineHeight_map] at ht
    exact le_trans (le_of_eq (congrArg (1 + ·) ht)) height
  intro i S req
  rw [Sample.ratio g, hg, h.degree i, Nat.cast_mul]
  apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr finrank_pos) (Nat.cast_pos.mpr h.pos))).mpr
  rw [mul_comm _ (sheetDegree E coord : ℝ), ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h.pos.ne')]
  refine mass.trans (Nat.cast_le.mpr ?_)
  let U := {φ : L →+* F | φ.comp (algebraMap E L) = i ∧ φ.comp p.toRingHom ∈ S}
  have sub : {τ : Q →+* F | τ ∘ z ∈ disk} ⊆ (fun φ => φ.comp j) '' U := by
    intro τ hτ
    have hn : 0 < Nat.card (fiber i coord (τ ∘ z)) := by
      rw [Nat.card_coe_set_eq, h.card]
      exact h.pos
    obtain ⟨⟨t, ht, hc⟩⟩ := (Nat.card_pos_iff.mp hn).1
    obtain ⟨v, hv, hi, hvc⟩ := req t ht (hc.symm ▸ (show τ ∘ z ∈ disk from hτ))
    obtain ⟨φ, hj, rfl⟩ := (h.up τ v (hvc.trans hc)).exists
    have hi' : φ.comp (algebraMap E L) = i := by
      rw [← hi]
      exact RingHom.ext fun a => congrArg φ (p.commutes a).symm
    exact ⟨φ, ⟨hi', hv⟩, hj⟩
  exact (Set.ncard_le_ncard sub).trans (Set.ncard_image_le U.toFinite)

end Full

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
