module

public import OAI.Yamabe.MomentMap.StabilizerDimension

namespace OAI

@[expose] public section

/-!
# A common zero has an additional infinitesimal stabilizer

For the companion representation, consider the kernel `t` of the diagonal
action on a nonzero zero of the full moment. Among the Hermitian generators
commuting with `t` there must be a nondiagonal generator killing this vector.
Indeed, the radial extension of the action is totally real and isotropic in
the fixed weight space. Rank-nullity and the weight count imply the claim.
-/

namespace Yamabe.MomentMap.Stabilizer

open Complex Finset
open scoped ComplexConjugate
noncomputable section
open Classical

abbrev OffDiagonal := Fin 3 → ℂ

/-- A Hermitian generator, with real diagonal and conjugate off-diagonals. -/
def hermitian (z : Diagonal) (u : OffDiagonal) : LieCoordinates
  | .inl (k, h) => if h = 0 then z k.castSucc else if h = 1 then u k else conj (u k)
  | .inr _ => z 3

@[simp] theorem hermitian_zero (z : Diagonal) : hermitian z 0 = diagonalLieCoordinates z := by
  funext i
  rcases i with ⟨k,h⟩ | ⟨⟩ <;> simp [hermitian, diagonalLieCoordinates]

theorem adj_hermitian (z : Diagonal) (u : OffDiagonal) : adj (hermitian z u) = hermitian z u := by
  funext i
  rcases i with ⟨k,h⟩ | ⟨⟩
  · fin_cases h <;> simp [adj, diagonalCoefficient, raise, lower, hermitian]
  · simp [adj, circle, hermitian]

def hermitianMap : Diagonal × OffDiagonal →ₗ[ℝ] LieCoordinates where
  toFun p := hermitian p.1 p.2
  map_add' p q := by
    funext i
    rcases i with ⟨k, h⟩ | ⟨⟩
    · fin_cases h <;> simp [hermitian]
    · simp [hermitian]
  map_smul' a p := by
    funext i
    rcases i with ⟨k, h⟩ | ⟨⟩
    · fin_cases h <;> simp [hermitian, Complex.real_smul]
    · simp [hermitian, Complex.real_smul]

def diagonalMap (v : CoefficientSpace) : Diagonal →ₗ[ℝ] CoefficientSpace :=
  ((infinitesimal v).restrictScalars ℝ).comp (hermitianMap.comp (LinearMap.inl ℝ Diagonal OffDiagonal))

/-- The diagonal infinitesimal stabilizer. -/
def stabilizer (v : CoefficientSpace) : DiagonalSpace := (diagonalMap v).ker

theorem mem_stabilizer (v : CoefficientSpace) (z : Diagonal) :
    z ∈ stabilizer v ↔ act (diagonalLieCoordinates z) v = 0 := by
  change act (hermitian z 0) v = 0 ↔ _
  rw [hermitian_zero]

theorem supported_iff (t : DiagonalSpace) (v : CoefficientSpace) :
    supported t v ↔ t ≤ stabilizer v := by
  constructor
  · intro h z hz
    rw [mem_stabilizer]
    funext w
    rw [act_diagonal]
    by_cases hw : w ∈ fixedWeights t
    · simp [(mem_filter.mp hw).2 z hz]
    · simp [h w hw]
  · intro h w hw
    by_contra he
    apply hw
    refine mem_filter.mpr ⟨mem_univ _, fun z hz => ?_⟩
    have hv := congrFun ((mem_stabilizer v z).mp (h hz)) w
    rw [act_diagonal, Pi.zero_apply, mul_eq_zero] at hv
    exact ofReal_eq_zero.mp (hv.resolve_right he)

def central (t : DiagonalSpace) (u : OffDiagonal) : Prop :=
  ∀ k, k ∉ freeFactors t → u k = 0

theorem bracket_central {t : DiagonalSpace} (x : Diagonal) (hx : x ∈ t)
    (z : Diagonal) (u : OffDiagonal) (hu : central t u) :
    bracket (diagonalLieCoordinates x) (hermitian z u) = 0 := by
  funext i
  rcases i with ⟨k,h⟩ | ⟨⟩
  · by_cases hk : k ∈ freeFactors t
    · have he : x k.castSucc = 0 := (mem_filter.mp hk).2 x hx
      simp [bracket, diagonalCoefficient, raise, lower, diagonalLieCoordinates, he]
    · simp [bracket, diagonalCoefficient, raise, lower, diagonalLieCoordinates, hermitian, hu k hk]
  · rfl

theorem supported_central {v : CoefficientSpace} {t : DiagonalSpace} (hs : supported t v)
    (z : Diagonal) (u : OffDiagonal) (hu : central t u) : supported t (act (hermitian z u) v) := by
  rw [supported_iff] at hs ⊢
  intro x hx
  rw [mem_stabilizer]
  have he := bracket_act (diagonalLieCoordinates x) (hermitian z u) v
  rw [bracket_central x hx z u hu, zero_act, (mem_stabilizer v x).mp (hs hx), act_zero,
    sub_zero] at he
  exact he.symm

abbrev CentralOffDiagonal (t : DiagonalSpace) := ↥(freeFactors t) → ℂ

def offMap (t : DiagonalSpace) : CentralOffDiagonal t →ₗ[ℝ] OffDiagonal where
  toFun u k := if hk : k ∈ freeFactors t then u ⟨k, hk⟩ else 0
  map_add' _ _ := by funext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by funext k; simp only [Pi.smul_apply]; split_ifs <;> simp

theorem offMap_central (t : DiagonalSpace) (u : CentralOffDiagonal t) : central t (offMap t u) := by
  intro k hk
  simp [offMap, hk]

theorem offMap_injective (t : DiagonalSpace) : Function.Injective (offMap t) := by
  intro u v h
  funext k
  simpa [offMap, k.property] using congrFun h k.val

abbrev RadialExtension (t : DiagonalSpace) := ℝ × (Diagonal × CentralOffDiagonal t)

def centralMap (t : DiagonalSpace) : RadialExtension t →ₗ[ℝ] LieCoordinates :=
  hermitianMap.comp (((LinearMap.id : Diagonal →ₗ[ℝ] Diagonal).prodMap (offMap t)).comp
    (LinearMap.snd ℝ ℝ (Diagonal × CentralOffDiagonal t)))

/-- Add the independent radial direction to the real Hermitian centralizer. -/
def radialAction (v : CoefficientSpace) (t : DiagonalSpace) :
    RadialExtension t →ₗ[ℝ] CoefficientSpace :=
  (LinearMap.fst ℝ ℝ (Diagonal × CentralOffDiagonal t)).smulRight v +
    ((infinitesimal v).restrictScalars ℝ).comp (centralMap t)

theorem radialAction_apply (v : CoefficientSpace) (t : DiagonalSpace) (p : RadialExtension t) :
    radialAction v t p = p.1 • v + act (hermitian p.2.1 (offMap t p.2.2)) v := rfl

theorem radial_rank {v : CoefficientSpace} (hv : moment v = 0) :
    2 * Module.finrank ℝ (radialAction v (stabilizer v)).range ≤
      (fixedWeights (stabilizer v)).card := by
  apply isotropic_bound
  · rintro ⟨_, p, rfl⟩
    have hs := (supported_iff (stabilizer v) v).mpr le_rfl
    have hc := supported_central hs p.2.1 _ (offMap_central (stabilizer v) p.2.2)
    intro i hi
    simp [radialAction_apply, hs i hi, hc i hi]
  · rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩
    simp only [radialAction_apply, radial_pairing hv, map_add, conj_ofReal,
      tangent_real hv (adj_hermitian _ _) (adj_hermitian _ _)]
  · rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩
    exact radial_iso hv _ _ _ _

theorem radial_kernel {v : CoefficientSpace} (hv : moment v = 0) (hne : v ≠ 0) {t : DiagonalSpace}
    (p : RadialExtension t) (hp : p ∈ (radialAction v t).ker) :
    p.1 = 0 ∧ act (hermitian p.2.1 (offMap t p.2.2)) v = 0 := by
  change p.1 • v + act (hermitian p.2.1 (offMap t p.2.2)) v = 0 at hp
  have he := congrArg (pairing v) hp
  rw [pairing_zero, pairing_add, pairing_rsmul, pairing_self,
    ((moment_zero_iff v).1 hv _).1, add_zero, mul_eq_zero] at he
  have hv' : (normSq v : ℂ) ≠ 0 := by
    rw [ne_eq, ofReal_eq_zero, MomentMap.normSq_eq_zero]
    exact hne
  have hz := ofReal_eq_zero.mp (he.resolve_right hv')
  exact ⟨hz, by simpa [hz] using hp⟩

/-- Every nonzero common zero has a stabilizer commuting with the diagonal
kernel and having at least one nonzero off-diagonal component. -/
theorem extra_kernel {v : CoefficientSpace} (hv : moment v = 0) (hne : v ≠ 0) :
    ∃ z u, central (stabilizer v) u ∧ u ≠ 0 ∧ act (hermitian z u) v = 0 := by
  let t := stabilizer v
  let f := radialAction v t
  by_contra he
  have off_zero (p : f.ker) : p.val.2.2 = 0 := by
    apply offMap_injective t
    rw [map_zero]
    by_contra ho
    exact he ⟨p.val.2.1, offMap t p.val.2.2, offMap_central _ _, ho,
      (radial_kernel hv hne _ p.property).2⟩
  have diag_mem (p : f.ker) : p.val.2.1 ∈ t := by
    rw [mem_stabilizer]
    have h := (radial_kernel hv hne _ p.property).2
    simpa only [off_zero, map_zero, hermitian_zero] using h
  let proj : f.ker →ₗ[ℝ] t :=
    { toFun := fun p => ⟨p.val.2.1, diag_mem p⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective proj := by
    intro p q h
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [(radial_kernel hv hne _ p.property).1, (radial_kernel hv hne _ q.property).1]
    · exact congrArg Subtype.val h
    · rw [off_zero, off_zero]
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have hr : 2 * Module.finrank ℝ f.range ≤ (fixedWeights t).card := radial_rank hv
  have hd := f.finrank_range_add_finrank_ker
  have hext : Module.finrank ℝ (RadialExtension t) = 5 + 2 * (freeFactors t).card := by
    simp [RadialExtension, Diagonal, CentralOffDiagonal, Module.finrank_prod, finrank_complex_family,
      Module.finrank_fintype_fun_eq_card]
    omega
  rw [hext] at hd
  have hc := fixed_weight_bound t
  omega

end
end Yamabe.MomentMap.Stabilizer

end
end OAI

namespace OAI

@[expose] public section

/-!
# Special unitary basis changes of one simple factor

To diagonalize a single traceless Hermitian generator it suffices to use a
special unitary matrix with real diagonal. We act on the companion spinor
by this matrix, its symmetric square, or the identity as appropriate.
-/

namespace Yamabe.MomentMap.Stabilizer

open Complex Finset
open scoped ComplexConjugate
noncomputable section

/-- The matrix with rows (a, b) and (-conj b, a). -/
structure SpecialUnitaryRotation where
  a : ℝ
  b : ℂ
  unitary : a ^ 2 + b.normSq = 1

def SpecialUnitaryRotation.inv (g : SpecialUnitaryRotation) : SpecialUnitaryRotation :=
    ⟨g.a, -g.b, by simpa using g.unitary⟩

theorem SpecialUnitaryRotation.det_eq_one (g : SpecialUnitaryRotation) :
    (g.a : ℂ) ^ 2 + g.b * conj g.b = 1 := by
  rw [mul_conj]
  exact_mod_cast g.unitary

@[simp] theorem SpecialUnitaryRotation.inv_inv (g : SpecialUnitaryRotation) : g.inv.inv = g := by cases g; simp [SpecialUnitaryRotation.inv]

def spin2 (g : SpecialUnitaryRotation) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![g.a * u 0 + g.b * u 1, -conj g.b * u 0 + g.a * u 1]

def spin3 (g : SpecialUnitaryRotation) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let a : ℂ := g.a
  let b := g.b
  ![a ^ 2 * u 0 + Real.sqrt 2 * a * b * u 1 + b ^ 2 * u 2,
    -Real.sqrt 2 * a * conj b * u 0 + (a ^ 2 - b * conj b) * u 1 + Real.sqrt 2 * a * b * u 2,
    conj b ^ 2 * u 0 - Real.sqrt 2 * a * conj b * u 1 + a ^ 2 * u 2]

def turn (k : Fin 3) (g : SpecialUnitaryRotation) (v : CoefficientSpace) : CoefficientSpace
  | .inl (a, b, c) =>
      if k = 0 then spin2 g (fun i => v (.inl (i, b, c))) a
      else if k = 1 then spin2 g (fun i => v (.inl (a, i, c))) b
      else spin2 g (fun i => v (.inl (a, b, i))) c
  | .inr (a, b, d) =>
      if k = 0 then spin2 g (fun i => v (.inr (i, b, d))) a
      else if k = 1 then spin3 g (fun i => v (.inr (a, i, d))) b
      else v (.inr (a, b, d))

theorem spin2_inv (g : SpecialUnitaryRotation) (u : Fin 2 → ℂ) (i) : spin2 g.inv
    (spin2 g u) i = u i := by
  calc
    _ = ((g.a : ℂ) ^ 2 + g.b * conj g.b) * u i := by
      fin_cases i <;> simp [spin2, SpecialUnitaryRotation.inv] <;> ring
    _ = _ := by rw [g.det_eq_one, one_mul]

theorem spin3_inv (g : SpecialUnitaryRotation) (u : Fin 3 → ℂ) (i) : spin3 g.inv
    (spin3 g u) i = u i := by
  calc
    _ = ((g.a : ℂ) ^ 2 + g.b * conj g.b) ^ 2 * u i := by
      fin_cases i <;> simp [spin3, SpecialUnitaryRotation.inv] <;> ring_nf <;> rw [sqrt2_sq] <;> ring
    _ = _ := by rw [g.det_eq_one, one_pow, one_mul]

theorem turn_inv (k : Fin 3) (g : SpecialUnitaryRotation) (v : CoefficientSpace) : turn k g.inv
    (turn k g v) = v := by
  funext i
  rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> fin_cases k <;> simp [turn, spin2_inv, spin3_inv]

theorem turn_zero (k : Fin 3) (g : SpecialUnitaryRotation) : turn k g 0 = 0 := by
  have h₂ (i) : spin2 g (fun _ => 0) i = 0 := by fin_cases i <;> simp [spin2]
  have h₃ (i) : spin3 g (fun _ => 0) i = 0 := by fin_cases i <;> simp [spin3]
  funext i
  rcases i with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [turn, h₂, h₃]

set_option maxHeartbeats 4000000 in
theorem turn_adjoint (k : Fin 3) (g : SpecialUnitaryRotation) (v w : CoefficientSpace) :
    pairing (turn k g v) w = pairing v (turn k g.inv w) := by
  fin_cases k <;>
    simp [pairing, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
      turn, spin2, spin3, SpecialUnitaryRotation.inv] <;> ring

theorem turn_pairing (k : Fin 3) (g : SpecialUnitaryRotation) (v w : CoefficientSpace) :
    pairing (turn k g v) (turn k g w) = pairing v w := by
  rw [turn_adjoint, turn_inv]

set_option maxHeartbeats 4000000 in
theorem turn_J (k : Fin 3) (g : SpecialUnitaryRotation) (v : CoefficientSpace) : J
    (turn k g v) = turn k g (J v) := by
  funext i
  rcases i with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [turn, J, sign, spin2, spin3] <;> ring

theorem turn_omega (k : Fin 3) (g : SpecialUnitaryRotation) (v w : CoefficientSpace) :
    omega (turn k g v) (turn k g w) = omega v w := by
  simp only [omega, turn_J, turn_pairing]

end
end Yamabe.MomentMap.Stabilizer

end

end OAI
