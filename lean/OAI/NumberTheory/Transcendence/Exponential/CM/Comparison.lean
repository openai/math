module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.UVE

/-!
# The vector-extension period comparison in marked coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp.Mark

open CategoryTheory AlgebraicGeometry Matrix Module

variable [ExpTheory]
variable {S : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ}
variable {n : Type*} [Fintype n] (m : G.Mark s n) (E : G.VecExt)

/-- The period comparison for a vector extension. -/
def sharp : (n → ℂ) →ₗ[ℂ] E.total.Lie s :=
  ∑ i, (LinearMap.proj i).smulRight (E.liftQ s (m.basisRat i) : E.total.Lie s)

lemma sharp_sum (v : n → ℂ) :
    m.sharp E v = ∑ i, v i • (E.liftQ s (m.basisRat i) : E.total.Lie s) := by
  rw [sharp, LinearMap.sum_apply]
  rfl

lemma sharp_p (v : n → ℂ) :
    E.p.d s (m.sharp E v) = m.period v := by
  simp [sharp_sum, period_sum]

lemma sharp_rat (v : n → ℚ) :
    m.sharp E (fun i => (v i : ℂ)) = E.liftQ s (m.rat v) := by
  rw [sharp_sum, m.rat_sum v]
  simp [Rat.cast_smul_eq_qsmul]

lemma sharp_int (hi : m.Integral) (v : n → ℤ) :
    m.sharp E (fun i => (v i : ℂ)) = E.liftZ s (m.int hi v) := by
  have e : m.rat (fun i => v i) = G.incQ s (m.int hi v) :=
    Subtype.ext (by simp [rat_apply, int_apply])
  simpa [e] using m.sharp_rat E (fun i => v i)

lemma sharp_mem (v : n → ℚ) :
    m.sharp E (fun i => (v i : ℂ)) ∈ E.total.latticeQ s := by
  rw [sharp_rat]
  exact Subtype.property _

lemma sharp_mem_iff (v : E.total.Lie s) :
    v ∈ E.total.latticeQ s ↔ ∃ w : n → ℚ, m.sharp E (fun i => (w i : ℂ)) = v := by
  constructor
  · intro hv
    obtain ⟨z, hz⟩ := (E.liftQ s).surjective ⟨v, hv⟩
    obtain ⟨w, rfl⟩ := m.rat.surjective z
    exact ⟨w, by rw [sharp_rat, hz]⟩
  · rintro ⟨w, rfl⟩
    exact m.sharp_mem _ w

lemma sharp_bijective_of_balanced (h : E.total.Balanced s) :
    Function.Bijective (m.sharp E) := by
  have he : finrank ℂ (n → ℂ) = finrank ℂ (E.total.Lie s) := by
    rw [finrank_pi, h.finrank, ← finrank_latticeQ, ← (E.liftQ s).finrank_eq,
      finrank_eq_card_basis m.basisRat]
  rw [Function.Bijective, LinearMap.injective_iff_surjective_of_finrank_eq_finrank he,
    and_self, ← LinearMap.range_eq_top]
  apply top_unique
  rw [← h.span]
  refine Submodule.span_le.mpr (fun v hv => ?_)
  obtain ⟨w, hw⟩ := (m.sharp_mem_iff E v).mp (lattice_le_latticeQ hv)
  exact ⟨_, hw⟩

lemma sharp_bijective [UVETheory] {k : Type} [Field k]
    {A : AGp (Sp k)} {q : (Sp k).pt ℂ}
    (m : A.Mark q n) {E : A.VecExt} (hA : A.Semi) (hE : E.Universal) :
    Function.Bijective (m.sharp E) :=
  m.sharp_bijective_of_balanced E (hE.balanced hA q)

lemma lift_ext {F₁ F₂ : (n → ℂ) →ₗ[ℂ] E.total.Lie s}
    (hp : ∀ v, E.p.d s (F₁ v) = E.p.d s (F₂ v))
    (h₁ : ∀ v : n → ℚ, F₁ (fun i => (v i : ℂ)) ∈ E.total.latticeQ s)
    (h₂ : ∀ v : n → ℚ, F₂ (fun i => (v i : ℂ)) ∈ E.total.latticeQ s) : F₁ = F₂ := by
  classical
  have he (v : n → ℚ) : F₁ (fun i => (v i : ℂ)) = F₂ (fun i => (v i : ℂ)) :=
    congrArg Subtype.val ((E.bijective_dQ s).injective (a₁ := ⟨_, h₁ v⟩)
      (a₂ := ⟨_, h₂ v⟩) (Subtype.ext (hp _)))
  refine (Pi.basisFun ℂ n).ext (fun i => ?_)
  rw [show Pi.basisFun ℂ n i = fun j => (((Pi.single i 1 : n → ℚ) j) : ℂ)
    by ext j; by_cases h : j = i <;> simp [h]]
  exact he _

lemma eq_sharp {F : (n → ℂ) →ₗ[ℂ] E.total.Lie s}
    (hp : ∀ v, E.p.d s (F v) = m.period v)
    (hm : ∀ v : n → ℚ, F (fun i => (v i : ℂ)) ∈ E.total.latticeQ s) :
    F = m.sharp E :=
  lift_ext E (fun v => (hp _).trans (m.sharp_p E v).symm) hm (m.sharp_mem E)

variable {m E}

lemma Rep.sharp {n' : Type*} [Fintype n'] {m' : H.Mark s n'} {E' : H.VecExt}
    {f : G ⟶ H} {P : Matrix n' n ℚ}
    (hr : m.Rep m' (f.d s) P)
    {g : E.total ⟶ E'.total} (hg : g ≫ E'.p = E.p ≫ f) (v : n → ℂ) :
    g.d s (m.sharp E v) = m'.sharp E' (P.map Rat.cast *ᵥ v) := by
  suffices (g.d s).comp (m.sharp E) =
      (m'.sharp E').comp (P.map Rat.cast).mulVecLin from DFunLike.congr_fun this v
  apply lift_ext E'
  · intro w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply, ← d_comp, hg,
      d_comp, LinearMap.comp_apply, sharp_p, sharp_p, hr.period]
    rfl
  · intro w
    exact d_latticeQ _ _ (m.sharp_mem E w)
  · intro w
    change m'.sharp E' (_ *ᵥ _) ∈ _
    rw [rat_mulVec]
    exact m'.sharp_mem _ _

lemma sharp_map {E' : G.VecExt}
    {g : E.total ⟶ E'.total} (hg : g ≫ E'.p = E.p) (v : n → ℂ) :
    g.d s (m.sharp E v) = m.sharp E' v := by
  classical
  have h : m.Rep m (Hom.d (𝟙 G) s) 1 := by rw [d_id]; exact m.rep_id
  rw [h.sharp (g := g) (by simp [hg])]
  simp

end OAI.NumberTheory.Transcendence.AGp.Mark
