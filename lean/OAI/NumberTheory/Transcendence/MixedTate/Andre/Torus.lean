module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Betti
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Integral

/-!
# Torus compatibility

Integral markings give homeomorphisms identifying Betti bases with
one and the same basis for a real torus.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.AGp.Mark

open Betti

variable {n : Type} [DecidableEq n]

/-- Unit loops in coordinates. -/
def torusLoop (j : n) : Path (0 : Torus n) 0 where
  toFun t := mkTorus ((t : ℝ) • Pi.single j 1)
  continuous_toFun := isOpenQuotientMap_mkTorus.continuous.comp
    (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by
    change mkTorus ((1 : ℝ) • _) = 0
    rw [one_smul, mkTorus_eq_zero]
    exact ⟨Pi.single j 1, funext fun i => by simp [Pi.single_apply]⟩

abbrev TBody (n : Type) := Basis n ℂ (cohom ℂ (Torus n) 1)

def IsTorusBasis (b : TBody n) : Prop :=
  ∀ x j, b.repr x j = loopValue (torusLoop j) x

lemma IsTorusBasis.unique {b b' : TBody n}
    (h : IsTorusBasis b) (h' : IsTorusBasis b') : b = b' := by
  ext i
  apply b.repr.injective
  ext j
  rw [Basis.repr_self, h, ← h', Basis.repr_self]

variable [Fintype n] {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ} [ExpTheory]
  (m : A.Mark s n) (av : A.AbVar) (hi : m.Integral)

def torusHomeo (m : A.Mark s n) (av : A.AbVar) (hi : m.Integral) :
    Torus n ≃ₜ A.alg.pt s where
  toEquiv := (m.torus av.toGood hi).toEquiv
  continuous_toFun := m.continuous_torus av.toGood hi
  continuous_invFun := m.continuous_torus_symm av.toGood hi

lemma loopValue_pull_torus (j : n) (x) :
    loopValue (torusLoop j) (pullH ℂ (m.torusHomeo av hi) 1 x) =
      (m.bettiAlg av ℂ).repr x j := by
  have := av.connected s
  let φ : C(Torus n, A.pt s) := ⟨m.torus av.toGood hi, m.continuous_torus av.toGood hi⟩
  change loopValue _ (pullH ℂ φ 1 x) = A.hBettiQ s x (m.basisRat j)
  erw [pullH_apply, loopValue_pull, ← hBettiQ_loopLog]
  congr 1
  apply Subtype.ext
  simp only [incQ_val, coe_loopLog, coe_basisRat]
  rw [pathLog_eq_sub_of_exp (f := fun t => (t : ℝ) • m.basisReal j)
    (continuous_subtype_val.smul continuous_const)]
  · simp
  · intro t
    rw [← real_single, ← map_smul]
    exact (m.torus_cast av.toGood hi _).symm

lemma exists_torusBasis (m : A.Mark s n) (av : A.AbVar) (hi : m.Integral) :
    ∃ b : TBody n, IsTorusBasis b := by
  let e := LinearEquiv.ofBijective _
    (pullH_bijective ℂ (m.torusHomeo av hi : C(Torus n, A.alg.pt s))
      (m.torusHomeo av hi).isHomeomorph 1)
  refine ⟨(m.bettiAlg av ℂ).map e, ?_⟩
  intro x j
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (loopValue_pull_torus m av hi j x).symm

variable {b : TBody n}

lemma pull_torus_basis (hb : IsTorusBasis b) (i : n) :
    pullH ℂ (m.torusHomeo av hi) 1 (m.bettiAlg av ℂ i) = b i := by
  apply b.repr.injective
  ext j
  rw [hb, loopValue_pull_torus, Basis.repr_self, Basis.repr_self]

lemma transition_matrix (hb : IsTorusBasis b) (M : (Matrix n n ℤ)ˣ)
    (δ : C(Torus n, Torus n))
    (hδ : ∀ x, m.torusHomeo av hi (δ x) =
      (m.changeZ M).torusHomeo av (hi.changeZ M) x) :
    LinearMap.toMatrix b b (pullH ℂ δ 1) =
      (M.val.map (Int.castRingHom ℂ))ᵀ := by
  have h := m.changeZ_rep M
  rw [← d_id] at h
  have q := h.toMatrix_pull av ℂ av
  rw [id_alg, SFT.id_an, pullH_id] at q
  have eq : (m.torusHomeo av hi : C(Torus n, A.alg.pt s)).comp δ =
      ((m.changeZ M).torusHomeo av (hi.changeZ M) : C(Torus n, A.alg.pt s)) :=
    ContinuousMap.ext hδ
  ext i j
  rw [LinearMap.toMatrix_apply, hb, ← pull_torus_basis m av hi hb,
    ← pullH_comp_apply, eq, loopValue_pull_torus]
  simpa [LinearMap.toMatrix_apply] using congrArg (fun Q => Q i j) q

lemma conjugate_pull (hb : IsTorusBasis b)
    (δ : C(Torus n, Torus n)) (h : C(A.alg.pt s, A.alg.pt s))
    (e : ∀ x, m.torusHomeo av hi (δ x) = h (m.torusHomeo av hi x)) :
    LinearMap.toMatrix (m.bettiAlg av ℂ) (m.bettiAlg av ℂ) (pullH ℂ h 1) =
      LinearMap.toMatrix b b (pullH ℂ δ 1) := by
  have eh : (m.torusHomeo av hi : C(Torus n, A.alg.pt s)).comp δ =
      h.comp (m.torusHomeo av hi) := ContinuousMap.ext e
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb, ← pull_torus_basis m av hi hb,
    ← pullH_comp_apply, eh, pullH_comp_apply, loopValue_pull_torus]

omit [DecidableEq n] in
lemma cart_torus {Y : Scheme.{0}} {u : Y ⟶ S} {y : Y.pt ℂ}
    {B : AGp Y} (c : Cart u B A) (bv : B.AbVar) (e : u.pt y = s) :
    ∃ m' : B.Mark y n, ∃ hi' : m'.Integral, m'.J = m.J ∧
      ∀ x, c.alg.hom.pt (m'.torusHomeo bv hi' x).val = (m.torusHomeo av hi x).val := by
  refine ⟨m.transport (c.d e).symm (c.symm_d_mem_latticeQ e),
    (transport_integral_iff _ _ _ (c.symm_d_mem_lattice e)).mpr hi, transport_J .., ?_⟩
  intro x
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_mkTorus.surjective x
  have h (m' : B.Mark y n) (i : m'.Integral) (x) :
      c.alg.hom.pt (m'.torusHomeo bv i x).val =
        (c.pt e (m'.torus bv.toGood i x)).val := by rw [c.pt_val]; rfl
  rw [h]
  change _ = (m.torus av.toGood hi _).val
  rw [torus_cast, torus_cast]
  change (c.pt e (B.exp y ((transport ..).real v))).val = _
  rw [c.pt_exp, transport_real, LinearEquiv.apply_symm_apply]
  rfl

end OAI.NumberTheory.Transcendence.AGp.Mark
