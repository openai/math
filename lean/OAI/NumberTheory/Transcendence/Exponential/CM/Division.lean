module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Tower
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Compare
import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-!
# Division action, endomorphisms and pairing

For a vertex acting by division, its Galois matrices commute with
endomorphisms; and they act by cyclotomic similitudes for any
Weil-compatible polarization. First work level by level, then obtain
identities at each prime viewed in ℂ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry Matrix

variable {n : Type}

namespace AGp

variable {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ} (m : A.Mark s n) (hi : m.Integral)

section End

variable [Fintype n] [DecidableEq n] [ExpTheory]

/-- Integral matrix of an endomorphism. -/
def Mark.endZ (f : A.End) : Matrix n n ℤ :=
  LinearMap.toMatrix' ((m.int hi).symm.toLinearMap ∘ₗ f.dZ s ∘ₗ (m.int hi).toLinearMap)

lemma Mark.int_endZ (f : A.End) (v : n → ℤ) :
    m.int hi (m.endZ hi f *ᵥ v) = f.dZ s (m.int hi v) := by
  rw [Mark.endZ, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

lemma Mark.Rep.map_endZ {m : A.Mark s n} {f : A.End} {H : Matrix n n ℚ}
    (h : m.Rep m (f.d s) H) (hi : m.Integral) :
    (m.endZ hi f).map Int.cast = H := by
  ext i j
  apply Rat.cast_injective (α := ℝ)
  have he := congrArg Subtype.val (m.int_endZ hi f (Pi.single j 1))
  rw [mulVec_single_one, int_apply, dZ_val, int_single, coe_basisInt, ← real_single,
    h.real, mulVec_single_one] at he
  rw [map_apply, Rat.cast_intCast]
  exact congrFun (m.real.injective he) i

end End

namespace Riemann
variable [Fintype n] (P : A.Riemann s)

/-- Integral polarization matrix. -/
def matrixZ : Matrix n n ℤ :=
  of fun i j => P.intForm (m.basisInt hi i) (m.basisInt hi j)

lemma map_matrixZ :
    (P.matrixZ m hi).map Int.cast = P.matrix m := by
  ext i j
  apply Rat.cast_injective (α := ℝ)
  simp [matrixZ, matrix_apply]

lemma intForm_int (v w : n → ℤ) :
    P.intForm (m.int hi v) (m.int hi w) = v ⬝ᵥ (P.matrixZ m hi *ᵥ w) := by
  rw [m.int_sum hi v, map_sum, LinearMap.sum_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, m.int_sum hi w, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

lemma cyclo_int (v w : n → ℤ) (k : ℕ) :
    P.cyclo k (m.int hi v) (m.int hi w) = (tateChar k
      ((Int.cast ∘ v) ⬝ᵥ ((P.matrixZ m hi).map Int.cast *ᵥ (Int.cast ∘ w))) : ℂ) := by
  have e : ((Int.cast ∘ v) ⬝ᵥ ((P.matrixZ m hi).map Int.cast *ᵥ (Int.cast ∘ w)) : ZMod k) =
      P.intForm (m.int hi v) (m.int hi w) := by
    rw [intForm_int]
    simp [dotProduct, mulVec]
  rw [e, coe_tateChar_intCast, cyclo, tatePeriod]
  congr 1
  ring

end Riemann

end AGp

namespace Exponential

open AGp Drive Peak Arith.Local

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable [Fintype n] [DecidableEq n]
variable {A : AGp (Sp K)} {m : A.Mark (fiber K) n} {hi : m.Integral} {V : Vertex K n}

namespace DivisionGrid

variable {k : ℕ} [NeZero k] (g : DivisionGrid m hi V k)

lemma point_cast (v : n → ℤ) :
    A.includeBar (g.point (Int.cast ∘ v)) = divide k (m.int hi v) :=
  g.cast v

omit [Fintype n] [DecidableEq n] in
private lemma lift (x : n → ZMod k) : ∃ v : n → ℤ, Int.cast ∘ v = x :=
  ⟨fun i => (x i).val, by ext; simp⟩

lemma point_add (x y : n → ZMod k) : g.point (x + y) = g.point x + g.point y := by
  obtain ⟨v,rfl⟩ := lift x
  obtain ⟨w,rfl⟩ := lift y
  have e : (Int.cast ∘ v) + (Int.cast ∘ w) = (Int.cast ∘ (v + w) : n → ZMod k) := by
    ext; simp
  apply A.includeBar_injective
  rw [map_add, e, point_cast, point_cast, point_cast]
  simp [divide, smul_add]

def pointAdd : (n → ZMod k) →+ A.pt (bar K) :=
  AddMonoidHom.mk' _ g.point_add

lemma point_zsmul (a : ℤ) (x : n → ZMod k) :
    g.point (a • x) = a • g.point x :=
  map_zsmul g.pointAdd a x

lemma injective : Function.Injective g.point := by
  refine (injective_iff_map_eq_zero g.pointAdd).mpr fun x hx => ?_
  obtain ⟨v,rfl⟩ := lift x
  have hd : (k : ℂ)⁻¹ • (m.int hi v).val ∈ A.lattice (fiber K) := by
    rw [mem_lattice]
    change divide k _ = _
    rw [← g.point_cast, show g.point _ = _ from hx, map_zero]
  obtain ⟨w,he⟩ := (m.int hi).surjective ⟨_,hd⟩
  have hv : k • w = v := by
    apply (m.int hi).injective
    rw [map_nsmul, he]
    refine Subtype.ext ?_
    change k • ((k : ℂ)⁻¹ • _) = _
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne k))]
  subst v
  ext
  simp

lemma point_end [ExpTheory] (f : A.End) (x : n → ZMod k) :
    g.point ((m.endZ hi f).map Int.cast *ᵥ x) = f.pt _ (g.point x) := by
  obtain ⟨v,rfl⟩ := lift x
  have e : (m.endZ hi f).map Int.cast *ᵥ (Int.cast ∘ v) =
      (Int.cast ∘ (m.endZ hi f *ᵥ v) : n → ZMod k) :=
    (funext ((Int.castRingHom _).map_mulVec _ _)).symm
  apply A.includeBar_injective
  refine Eq.trans ?_ (f.naturality _ _ _)
  rw [e, point_cast, show A.map _ bar_complex = A.includeBar from rfl, point_cast,
    Mark.int_endZ, divide, divide, pt_exp, map_smul (f.d _)]
  rfl

include g

lemma comm [ExpTheory] (f : A.End) (σ : GK K) :
    Commute ((m.endZ hi f).map Int.cast) (V.galMod k σ).val := by
  refine ext_iff_mulVec.mpr fun x => g.injective ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, point_end, g.gal, g.gal, point_end]
  exact f.naturality ..

lemma similitude {P : A.Riemann (fiber K)} (hP : P.Weil) (σ : GK K) :
    let H := (P.matrixZ m hi).map (Int.cast : ℤ → ZMod k)
    let T := (V.galMod k σ).val
    Tᵀ * (H * T) = (modCyc k σ : ZMod k) • H := by
  obtain ⟨τ,hτ⟩ := galRes_surjective σ.val
  have he : (fiber K).map τ.toRingEquiv.toRingHom = fiber K := by
    simp [fiber]
    congr 1
    ext x
    exact (galRes_mem_GK K).mp (hτ.symm ▸ σ.property) _ x.property
  have hmap : τ.toRingEquiv.toRingHom.comp (algebraMap qbar ℂ) =
      (algebraMap qbar ℂ).comp (σ : GQ).toAlgHom.toRingHom :=
    RingHom.ext fun x => (by rw [← hτ]; exact (coe_galRes τ x).symm)
  intro H T
  have hd (v v' : n → ℤ) (h : Int.cast ∘ v' = T *ᵥ (Int.cast ∘ v)) :
      A.map _ he (divide k (m.int hi v)) = divide k (m.int hi v') := by
    rw [← g.point_cast, ← g.point_cast, h, g.gal, includeBar, galPt, AGp.map_map, AGp.map_map]
    exact DFunLike.congr_fun (AGp.map_congr hmap) _
  suffices ∀ x y, x ⬝ᵥ ((Tᵀ * (H * T)) *ᵥ y) =
      x ⬝ᵥ (((modCyc k σ : ZMod k) • H) *ᵥ y) by
    refine ext_iff_mulVec.mpr fun y => funext fun i => ?_
    simpa using this (Pi.single i 1) y
  intro x y
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨v,rfl⟩ := lift x
  obtain ⟨w,rfl⟩ := lift y
  obtain ⟨v',hv⟩ := lift (T *ᵥ (Int.cast ∘ v))
  obtain ⟨w',hw⟩ := lift (T *ᵥ (Int.cast ∘ w))
  have h := hP _ he k (NeZero.pos k) _ _ _ _ (hd _ _ hv) (hd _ _ hw)
  rw [P.cyclo_int, P.cyclo_int, hv, hw] at h
  refine injective_tateChar k (Subtype.ext ?_)
  rw [← gal_tateChar, ← hτ, coe_galRes]
  exact h.symm

end DivisionGrid

namespace OnDivision

variable (d : OnDivision m hi V)

omit [Fintype n] [DecidableEq n] in
private lemma extmod {M N : Matrix n n ZHat}
    (h : ∀ k, ∀ [NeZero k], M.map (ZHat.mod k) = N.map (ZHat.mod k)) :
    M = N :=
  Matrix.ext fun i j => ZHat.eq_of_mod fun k _ => congrArg (fun A => A i j) (h k)

omit [Fintype n] [DecidableEq n] in
lemma map_intMatrix {R S : Type} [CommRing R] [CommRing S] (H : Matrix n n ℤ)
    (φ : R →+* S) : (H.map Int.cast).map φ = H.map Int.cast := by
  ext
  simp

omit [Fintype n] [DecidableEq n] in
private lemma cast_intMatrix (H : Matrix n n ℤ) :
    (H.map Int.cast).map (Rat.cast : ℚ → ℂ) = H.map Int.cast :=
  map_intMatrix _ (Rat.castHom ℂ)

/-- Our map for p-adic components. -/
abbrev embed (p : Nat.Primes) : ZHat →+* ℂ := (stdEmbInt p).comp (ZHat.proj p)

include d

lemma comm [ExpTheory] {f : A.End} {H : Matrix n n ℚ}
    (hf : m.Rep m (f.d _) H) (p) (σ : GK K) :
    Commute (H.map Rat.cast) (V.galC p σ).val := by
  let M := m.endZ hi f
  have e : M.map Int.cast * (V.gal σ).val = (V.gal σ).val * M.map Int.cast := by
    refine extmod fun k _ => ?_
    rw [Matrix.map_mul, Matrix.map_mul, map_intMatrix]
    exact (d k).some.comm f σ
  have e' := congrArg (fun A => A.map (embed p)) e
  rw [Matrix.map_mul, Matrix.map_mul, map_intMatrix] at e'
  rw [← hf.map_endZ hi, cast_intMatrix]
  exact e'

lemma similitude {P : A.Riemann (fiber K)} (hP : P.Weil) (p) (σ : GK K) :
    let H := (P.matrix m).map (Rat.cast : ℚ → ℂ)
    let T := (V.galC p σ).val
    Tᵀ * (H * T) = embed p (cycHat σ) • H := by
  let M := (P.matrixZ m hi).map (Int.cast : ℤ → ZHat)
  have es {R : Type} [CommRing R] (φ : ZHat →+* R) (c : ZHat) :
      (c • M).map φ = φ c • M.map φ := by ext; simp
  have e : (V.gal σ).valᵀ * (M * (V.gal σ).val) = (cycHat σ : ZHat) • M := by
    refine extmod fun k _ => ?_
    rw [Matrix.map_mul, Matrix.map_mul, es, mod_cycHat]
    unfold M
    rw [map_intMatrix]
    exact (d k).some.similitude hP σ
  have e' := congrArg (fun A => A.map (embed p)) e
  rw [Matrix.map_mul, Matrix.map_mul, es] at e'
  unfold M at e'
  rw [map_intMatrix] at e'
  rw [← P.map_matrixZ m hi, cast_intMatrix]
  exact e'

end OnDivision
end Exponential
end OAI.NumberTheory.Transcendence
