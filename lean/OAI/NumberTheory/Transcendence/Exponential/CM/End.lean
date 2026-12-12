module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV

/-!
# Endomorphisms up to isogeny

In Lie and Betti coordinates. In particular over an algebraically
closed field inside ℂ, a complex structure from a marking determines
the image of the endomorphism algebra in rational matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped TensorProduct nonZeroDivisors

lemma ratTensor_denom {M : Type*} [AddCommGroup M] (x : ℚ ⊗[ℤ] M) :
    ∃ n : ℕ, 0 < n ∧ ∃ m : M, n • x = 1 ⊗ₜ[ℤ] m := by
  obtain ⟨⟨m,s⟩,e⟩ := IsLocalizedModule.surj ℤ⁰ (TensorProduct.mk ℤ ℚ M 1) x
  change (s : ℤ) • x = _ at e
  have hs : (s : ℤ) ≠ 0 := nonZeroDivisors.ne_zero s.property
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sq_nonneg (s : ℤ))
  refine ⟨n, ?_, s • m, ?_⟩
  · exact_mod_cast hn ▸ sq_pos_of_ne_zero hs
  · rw [← Nat.cast_smul_eq_nsmul ℤ, ← hn, sq, mul_smul, e, ← map_zsmul]
    rfl

namespace AGp

open CategoryTheory AlgebraicGeometry Matrix

variable {S : Scheme.{0}} (G : AGp S) (s : S.pt ℂ)

/-- Endomorphism algebra (up to isogeny). -/
abbrev EndQ := ℚ ⊗[ℤ] G.End

def ratEnd : G.End →+* G.EndQ :=
  Algebra.TensorProduct.includeRight.toRingHom

lemma ratEnd_apply (f : G.End) : G.ratEnd f = 1 ⊗ₜ[ℤ] f := rfl

/-- The differential representation. -/
def dEndQ : G.EndQ →ₐ[ℚ] Module.End ℂ (G.Lie s) :=
  AlgHom.liftEquiv ℤ ℚ _ _ (G.dEnd s).toIntAlgHom

lemma dEndQ_tmul (r : ℚ) (f : G.End) :
    G.dEndQ s (r ⊗ₜ[ℤ] f) = r • f.d s := rfl

@[simp] lemma dEndQ_ratEnd (f : G.End) :
    G.dEndQ s (G.ratEnd f) = f.d s := by
  rw [ratEnd_apply, dEndQ_tmul, one_smul]

variable {G}

lemma EndQ.denom (x : G.EndQ) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : G.End, n • x = G.ratEnd f :=
  ratTensor_denom x

variable [ExpTheory]

section

variable {k : Type} [Field k] {A : AGp (Sp k)} (s : (Sp k).pt ℂ)

lemma Good.dEndQ_injective (h : A.Good) :
    Function.Injective (A.dEndQ s) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, hn, f, e⟩ := x.denom
  have hf : f = 0 := h.d_injective s (by
    dsimp only
    rw [← dEndQ_ratEnd, ← e, map_nsmul, hx, smul_zero, d_zero])
  rw [hf, map_zero, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at e
  exact e.resolve_left (Nat.cast_ne_zero.mpr hn.ne')

lemma Good.ratEnd_injective (s : (Sp k).pt ℂ) (h : A.Good) :
    Function.Injective A.ratEnd :=
  fun _ _ e => h.d_injective s (by dsimp only; rw [← dEndQ_ratEnd, e, dEndQ_ratEnd])

end

namespace Mark

variable {s} {n : Type*} [DecidableEq n] [Fintype n]
    (m : G.Mark s n)

lemma exists_endoQ :
    ∃ p : G.EndQ →ₐ[ℚ] Matrix n n ℚ, ∀ x, m.Rep m (G.dEndQ s x) (p x) := by
  have ex (f : G.End) : ∃ P, m.Rep m (f.d s) P :=
    m.exists_rep m (d_latticeQ f)
  choose P h using ex
  let φ : G.End →+* Matrix n n ℚ :=
    { toFun := P
      map_one' := (h 1).unique_matrix (by rw [d_one]; exact m.rep_id)
      map_zero' := (h 0).unique_matrix (by rw [d_zero]; exact m.rep_zero m)
      map_add' f g := (h _).unique_matrix (by rw [d_add]; exact (h f).add (h g))
      map_mul' f g := (h _).unique_matrix (by rw [d_mul]; exact (h f).comp (h g)) }
  refine ⟨AlgHom.liftEquiv ℤ ℚ _ _ φ.toIntAlgHom, fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add, map_add]; exact ih.add jh
  | tmul r f => exact (h f).smul r

/-- Endomorphism algebra in marked coordinates. -/
def endoQ : G.EndQ →ₐ[ℚ] Matrix n n ℚ := m.exists_endoQ.choose

lemma rep_endoQ (x) : m.Rep m (G.dEndQ s x) (m.endoQ x) :=
  m.exists_endoQ.choose_spec x

lemma rep_ratEnd (f : G.End) : m.Rep m (f.d s) (m.endoQ (G.ratEnd f)) := by
  rw [← dEndQ_ratEnd]
  exact m.rep_endoQ _

lemma comm_endoQ (x) :
    (m.endoQ x).map Rat.cast * m.J = m.J * (m.endoQ x).map Rat.cast :=
  (m.rep_endoQ x).comm

variable {k : Type} [Field k] {A : AGp (Sp k)} {q : (Sp k).pt ℂ} (mA : A.Mark q n)

lemma endoQ_injective (h : A.Good) : Function.Injective mA.endoQ :=
  fun x y e => h.dEndQ_injective q ((mA.rep_endoQ x).unique_f (e.symm ▸ mA.rep_endoQ y))

variable [IsAlgClosed k] [HomTheory]

lemma mem_endoQ_range (h : A.AbVar) (P : Matrix n n ℚ) :
    P ∈ mA.endoQ.range ↔ P.map Rat.cast * mA.J = mA.J * P.map Rat.cast := by
  constructor
  · rintro ⟨x, rfl⟩
    exact mA.comm_endoQ x
  · intro hP
    obtain ⟨r, hr, f, hf⟩ := mA.exists_hom_nsmul mA h h P hP
    refine ⟨(r : ℚ)⁻¹ • A.ratEnd f, ?_⟩
    change mA.endoQ _ = _
    rw [map_smul, (mA.rep_ratEnd f).unique_matrix hf, ← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr hr.ne')]

lemma exists_action (h : A.AbVar) {R : Type*} [Ring R] (ρ : R →+* Matrix n n ℚ)
    (hρ : ∀ r, (ρ r).map Rat.cast * mA.J = mA.J * (ρ r).map Rat.cast) :
    ∃ f : R →+* A.EndQ, ∀ r, mA.endoQ (f r) = ρ r := by
  let e := AlgEquiv.ofInjective mA.endoQ (mA.endoQ_injective h.toGood)
  let g := ρ.codRestrict mA.endoQ.range (fun r => (mA.mem_endoQ_range h _).mpr (hρ r))
  refine ⟨e.symm.toAlgHom.toRingHom.comp g, fun r => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g r))

end Mark

end AGp

end OAI.NumberTheory.Transcendence
