module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Period
public import OAI.NumberTheory.Transcendence.Exponential.CM.Theory
public import OAI.NumberTheory.Transcendence.Exponential.CM.Model
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI

/-!
# Realization of types

Assembles CMFacts and CMModel. Realize via theta arithmeticity and
algebraization, using full faithfulness for the field action.

We also choose simultaneous holomorphic periods on CM data. In suitable
algebraic Lie coordinates, multiplying periods by conjugates of elements
from any fixed finite set gives lattice vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open AlgebraicGeometry NumberField Module AGp CMData Siegel

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable [ExpTheory]

section Periods
variable [UVETheory]
variable {D : CMData E} {p : CMType E}

lemma CMData.HasType.periodCoordinates (hp : D.HasType p)
    {v : p → ℂ} (hv : ∀ x : p, D.Eigenperiod x.val (v x)) :
    ∃ b : Basis p ℂ (D.A.Lie cmPt),
      (∀ x, ∃ w : D.A.ratLie, D.A.extend cmPt w = b x) ∧
      (D.A.latticeQ cmPt : Set _) =
        Set.range (fun r : E => b.equivFun.symm fun x => x.val r * v x) := by
  classical
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨a, ha⟩ := D.exists_match m
  have h (x : E →+* ℂ) : m.period (x ∘ a) ≠ 0 ↔ x ∈ p :=
    (ha.hol_iff x).symm.trans (hp x)
  obtain ⟨b₀, hb₀⟩ := ha.split.basis p h
  let b : Basis p ℂ (D.A.Lie cmPt) :=
    b₀.unitsSMul (fun x => (Units.mk0 _ (hv x).ne)⁻¹)
  have hb (x : p) : b x = (v x)⁻¹ • m.period (x.val ∘ a) := by
    rw [show b = _ from rfl, Basis.unitsSMul_apply, hb₀]; rfl
  refine ⟨b, fun x => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (ray_iff (hv x).ne).mp
      ((hv x).mclass.symm ▸ ha.ray_period x.val)
    exact ⟨w, by rw [hb, ← hw, inv_smul_smul₀ (hv x).ne]⟩
  · have e (r : E) :
        b.equivFun.symm (fun x => x.val r * v x) = m.rat (a.traceDual.equivFun r) := by
      have tr : (fun i => (a.traceDual.equivFun r i : ℂ)) =
          ∑ x : E →+* ℂ, x r • (x ∘ a) := by
        ext
        simp only [Basis.equivFun_apply, Basis.traceDual_repr_apply, Finset.sum_apply,
          Pi.smul_apply, Function.comp_apply, smul_eq_mul, ← map_mul, sum_embeddings]
        rfl
      rw [Basis.equivFun_symm_apply, ← m.period_rat, tr, map_sum]
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro x hx
        have hz : m.period (x ∘ a) = 0 :=
          not_ne_iff.mp (fun ne => hx ⟨⟨x, (h x).mp ne⟩, rfl⟩)
        rw [map_smul, hz, smul_zero]
      · intro x
        rw [hb, smul_smul, mul_inv_cancel_right₀ (hv x).ne, map_smul]
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := m.rat.surjective ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := a.traceDual.equivFun.surjective z
      exact ⟨r, (e r).trans (congrArg Subtype.val hz)⟩
    · rintro ⟨r, rfl⟩
      dsimp only
      rw [e]
      exact Subtype.property _

lemma CMData.HasType.simultaneous [DecidableEq p] (hp : D.HasType p)
    {s : Set E} (hs : s.Finite) :
    ∃ (j : (p → ℂ) ≃ₗ[ℂ] D.A.Lie cmPt) (v : p → ℂ),
      (∀ x : p, D.Eigenperiod x.val (v x)) ∧
      (∀ x : p, ∃ w : D.A.ratLie, D.A.extend cmPt w = j (Pi.single x 1)) ∧
      ∀ r ∈ s, j (fun x => x.val r * v x) ∈ D.A.lattice cmPt := by
  choose v hv using fun x : p => D.exists_eigenperiod x.val
  obtain ⟨b, hb, he⟩ := hp.periodCoordinates hv
  have hq (r : s) : b.equivFun.symm (fun x => x.val r.val * v x) ∈ D.A.latticeQ cmPt :=
    he.ge ⟨r.val, rfl⟩
  choose k hk hm using fun r => mem_latticeQ.mp (hq r)
  let := hs.fintype
  let N := ∏ r, k r
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos (fun r _ => hk r)).ne'
  refine ⟨b.equivFun.symm, fun x => N * v x, fun x => ?_, fun x => ?_, fun r hr => ?_⟩
  · have ne := mul_ne_zero hN (hv x).ne
    exact (hv x).of_mclass_eq ne
      ((mclass_eq_mul ne (hv x).ne).mpr ⟨⟨N, qbar.natCast_mem _⟩, rfl⟩)
  · simpa using hb x
  · have e : (fun x : p => x.val r * (N * v x)) =
        N • (fun x : p => x.val r * v x) := by ext; simp [mul_left_comm]
    obtain ⟨l, hl⟩ : k ⟨r,hr⟩ ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    dsimp only
    rw [e, map_nsmul, hl, mul_comm _ l, mul_smul]
    exact nsmul_mem (hm ⟨r,hr⟩) _

end Periods

section Realize
variable [RealizeType] [CMArithmetic] [Theta.Algebraize]

omit [ExpTheory] in
lemma CMType.exists_model (p : CMType E) :
    ∃ (g : ℕ) (τ : Mat g) (M : Theta.Model τ cmPt)
      (b : Basis (Idx g) ℚ E), p.Pure M.mark.J b := by
  obtain ⟨g, τ, v, ht, _, hp, ⟨b', hb⟩, hc⟩ := RealizeType.realize p
  obtain ⟨b, rfl⟩ := exists_basis_of_embeddings v b' hb
  obtain ⟨M, _⟩ := Theta.Algebraize.arithmetic ht (CMArithmetic.arithmetic E ht hc) ∅
  exact ⟨_, _, M, b, M.eq.symm ▸ hp⟩

lemma CMType.exists_data [HomTheory] (p : CMType E) :
    ∃ D : CMData E, D.HasType p := by
  obtain ⟨_, _, M, b, hp⟩ := p.exists_model
  exact ⟨_, ofPure_hasType M.av M.mark b hp⟩

theorem CMFacts.assemblyStep [HomTheory] [UVETheory] : CMFacts where
  hol_star D := CMData.hol_star D
  exists_eigenperiod := CMData.exists_eigenperiod
  hol_eigenperiod he ha hv := he.eigenperiod ha hv
  exists_period_vector _ := CMData.exists_period_vector
  not_nonCM D := CMData.not_nonCM D
  exists_data := CMType.exists_data

theorem CMModel.assemblyStep [HomTheory] [UVETheory] : CMModel where
  realizes p _ z hz := by
    obtain ⟨_, _, M, b, hp⟩ := p.exists_model
    have h := ofPure_hasType M.av M.mark b hp
    obtain ⟨j, v, he, ha, hk⟩ := h.simultaneous hz.finite_powers
    refine ⟨_, _, M, _, j, v, rfl, h, he, ha, fun k => ?_⟩
    simpa only [map_pow] using! hk (z ^ k) ⟨k,rfl⟩

end Realize

end OAI.NumberTheory.Transcendence.Exponential
