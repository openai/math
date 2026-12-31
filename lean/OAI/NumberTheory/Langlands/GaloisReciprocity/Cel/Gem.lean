module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Stone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum

/-!
# Rank-one stones
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


open Matrix

-- Small projector lemmas from ../../ArithmeticIntersections/SpecSky/SkyMass (internal there).
section

variable {n : Type*} [Fintype n]
structure UnitProj (A : Matrix n n ℂ) : Prop where
  sq : A * A = A
  herm : Aᴴ = A
  tr : A.trace = 1

def projector (v : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  vecMulVec v.ofLp (star v.ofLp)

theorem projector_trace [DecidableEq n] (v : EuclideanSpace ℂ n) (R : Matrix n n ℂ) :
    (projector v * R).trace = ⟪v, toEuclideanLin R v⟫_ℂ := by
  rw [trace_mul_comm, projector, mul_vecMulVec, trace_vecMulVec]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem projector_unit (v : EuclideanSpace ℂ n) (hv : ‖v‖ = 1) : UnitProj (projector v) := by
  have e : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hv]
    simp
  constructor
  · rw [projector, vecMulVec_mul_vecMulVec, e, one_smul]
  · rw [projector, conjTranspose_vecMulVec, star_star]
  · rw [projector, trace_vecMulVec, dotProduct_comm,e]

end
section

variable {G : Type*} [Group G] [TopologicalSpace G] {X : UDual G}
theorem real_proj (hr : HasRealType X) :
    ∃ A : X.Mat, UnitProj A ∧ ∀ g, conj (X.poly A g) = X.poly A g := by
  obtain ⟨J,hJ,add,smul,norm,act⟩ := hr
  have : NeZero X.dim := ⟨X.dim_pos.ne'⟩
  obtain ⟨w,hwn⟩ := exists_ne (0 : X.Space)
  obtain ⟨u,hu,hn⟩ : ∃ u, J u = u ∧ u ≠ 0 := by
    by_cases hz : w + J w = 0
    · exact ⟨Complex.I • w, by rw [smul, Complex.conj_I,
        show J w = -w by rw [eq_neg_iff_add_eq_zero,add_comm,hz]]; simp, smul_ne_zero Complex.I_ne_zero hwn⟩
    · exact ⟨w + J w, by rw [add, hJ, add_comm], hz⟩
  let v := ((‖u‖⁻¹:ℝ):ℂ) • u
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hn]
  have eq : J v = v := by simp only [v, smul, hu, Complex.conj_ofReal]
  refine ⟨projector v, projector_unit v hv, fun g => ?_⟩
  rw [UDual.poly_apply, map_mul, map_natCast, projector_trace]

  let z := X.act g v
  have hz : J z = z := by rw [show z = X.act g v from rfl, act, eq]
  suffices conj ⟪v,z⟫_ℂ = ⟪v,z⟫_ℂ from congrArg ((X.dim:ℂ) * ·) this
  have h := congrArg (· ^ 2) (norm (v + Complex.I • z))
  rw [add, eq, smul, hz, Complex.conj_I, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ),
    inner_smul_right, inner_smul_right] at h
  simp at h
  exact Complex.conj_eq_iff_im.mpr (by linarith)

theorem exists_proj (X : UDual G) : ∃ A : X.Mat, UnitProj A :=
  ⟨_, projector_unit (EuclideanSpace.single ⟨0,X.dim_pos⟩ 1) (by simp)⟩

end

public theorem Mode.gem (X : UDual L.H) (hx : X ≠ 1) :
    ∃ z, Stone z (L.r * X.dim) ∧ (Mode.wave X hx).facet z = z ∧
      (HasRealType X → star z = z) := by
  obtain ⟨A,h,r⟩ : ∃ A : X.Mat, UnitProj A ∧
      (HasRealType X → ∀ g, conj (X.poly A g) = X.poly A g) := by
    by_cases hr : HasRealType X
    · obtain ⟨_,h,k⟩ := real_proj hr; exact ⟨_,h,fun _ => k⟩
    · obtain ⟨_,h⟩ := exists_proj X; exact ⟨_,h,fun e => (hr e).elim⟩
  have herm (g) : conj (X.poly A g⁻¹) = X.poly A g := by
    have ri : X.ρ g⁻¹ = (X.ρ g)ᴴ := URep.ρ_inv _ _
    rw [UDual.poly_apply,UDual.poly_apply,ri,map_mul,map_natCast,starRingEnd_apply,
      ←trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,h.herm,trace_mul_comm]
  refine ⟨port (Film.poly X A), ?_, ?_, ?_⟩
  · apply Stone.of_trace
    · rw [← port_mul,Film.poly_mul_poly,h.sq]
    · apply Reading.ext; intro x
      rw [Frame.rev_apply,port_coe,Film.coe_poly]
      induction x using Lab.byAdmission with
      | yes a =>
        rw [show (a:L.G)⁻¹ = a⁻¹.val from rfl,Lab.port_coe,Lab.port_coe,map_inv,
            map_mul,Complex.conj_ofReal,herm]
      | no x hx =>
        have hi : x⁻¹ ∉ L.A := fun e => hx (by simpa using L.A.inv_mem e)
        rw [Lab.port_blank _ hx, Lab.port_blank _ hi,map_zero]
    · rw [show (1:L.G) = (1:L.A).val from rfl,
          port_coe,Film.coe_poly,Lab.port_coe,map_one,UDual.poly_apply,map_one,
          mul_one,h.tr,mul_one,Complex.ofReal_mul,Complex.ofReal_natCast]
    · exact mul_pos L.pos (by exact_mod_cast X.dim_pos)
  · rw [Mode.facet_def,Mode.e, ←port_mul,Film.absorb]
  · intro hr
    rw [←port_conj]
    exact congrArg _ (Reading.ext _ _ (r hr))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
