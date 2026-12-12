module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.OrbitLattice
public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Algorithms
public import OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremG
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.NumberTheory.Transcendence.MumfordTate.A.DegreeBound
import OAI.NumberTheory.Transcendence.Torsion.Lattice

/-!
# Computing arithmetic and geometric fixed vectors

Orbit span for the matrix representation (plus a constant 1).
Also use level four to shrink.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

open Polytime Matrix Groups Marked MumfordTate

/-! ## Background -/

section

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {n : Type} [DecidableEq n] [Fintype n]
variable {Y : Sys K n} [Marked.Core]

/-- Comparison theorem applied. -/
lemma comparison (G : MumfordTate.G.TheoremG) {r} (h : (Basic Y).solves r) :
    Y.ComparisonResults :=
  G.comparison.comparison Y (basic_geometric h)

lemma adic (G : MumfordTate.G.TheoremG) {r} (h : (Basic Y).solves r) : IsAdic Y :=
  IsAdic.of_stable (comparison G h).etale (basic_stable h)

end

/-! ## Integral kernel bases -/

def scalar (n : Type*) (L : Type*) [CommRing L] :
    (n → ℤ) →ₛₗ[Int.castRingHom L] (n → L) where
  toFun x := Int.cast ∘ x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma scalar_over {n : Type*} [DecidableEq n] [Fintype n] (W : Summand n)
    (L : Type*) [CommRing L] :
    (W.over ℤ).spanMap (scalar n L) = W.over L :=
  (W.over_eq_span_map (Int.castRingHom L)).symm

section

variable {m n : Type*} [Fintype n] (A : Matrix m n ℤ)
variable (L : Type*) [Field L] [CharZero L]

lemma scalar_mem_ker (x : n → ℤ) :
    scalar n L x ∈ LinearMap.ker (A.map (Int.castRingHom L)).mulVecLin ↔
      x ∈ LinearMap.ker A.mulVecLin := by
  have h : scalar m L (A *ᵥ x) = A.map (Int.castRingHom L) *ᵥ scalar n L x :=
    funext ((Int.castRingHom L).map_mulVec A x)
  simp only [LinearMap.mem_ker, mulVecLin_apply, ← h]
  exact (map_eq_zero_iff _ (fun _ _ e =>
    funext (fun i => Int.cast_injective (α := L) (congrFun e i))))

variable [Finite m]

lemma scalar_ker :
    (LinearMap.ker A.mulVecLin).spanMap (scalar n L) =
      LinearMap.ker (A.map (Int.castRingHom L)).mulVecLin := by
  classical
  obtain ⟨W,h⟩ := Summand.exists_over (LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin)
  have e : W.over ℤ = LinearMap.ker A.mulVecLin := by
    ext x
    rw [← W.map_mem_over_iff (Int.castRingHom ℚ) Int.cast_injective, h]
    exact scalar_mem_ker A ℚ x
  rw [← e, scalar_over, show W.over L = vecSpan (algebraMap ℚ L) (W.over ℚ) from
    W.over_eq_span_map (algebraMap ℚ L), h, vecSpan_ker]
  rw [show (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = A.map (Int.castRingHom L)
      by ext; simp]

lemma scalar_li {v : n → m → ℤ} (h : LinearIndependent ℤ v) :
    LinearIndependent L (fun i j => (v i j : L)) := by
  have hz : LinearMap.ker (of v)ᵀ.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr h)
  change LinearIndependent L ((of v)ᵀ.map (Int.castRingHom L)).col
  apply mulVec_injective_iff.mp
  change Function.Injective ((of v)ᵀ.map (Int.castRingHom L)).mulVecLin
  rw [← LinearMap.ker_eq_bot, ← scalar_ker, hz, Submodule.spanMap_bot]

end

lemma fixedBasis_of_kernel {n m : Type} [DecidableEq n] [Fintype n] [Finite m]
    {H : Subgroup (GL n ℂ)} {d : ℕ} {v : Fin d → n → ℤ} {A : Matrix m n ℤ}
    (fixed : ∀ x : n → ℂ, (∀ g ∈ H, g.val *ᵥ x = x) ↔
      x ∈ LinearMap.ker (A.map (Int.castRingHom ℂ)).mulVecLin)
    (hv : LinearIndependent ℤ v)
    (h : Submodule.span ℤ (Set.range v) = LinearMap.ker A.mulVecLin) :
    FixedBasis H v where
  independent := scalar_li ℂ hv
  span x := by
    rw [fixed, ← scalar_ker, ← h, Submodule.spanMap_span_range]
    rfl
  integral x := by
    dsimp only
    rw [fixed, h]
    exact scalar_mem_ker A ℂ x

/-! ## Matrix orbit -/

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {Y : Sys K n}

lemma fixed_iff [NumberField K] (h : Y.ComparisonResults) (ℓ : Nat.Primes) (x : n → ℂ) :
    (∀ g ∈ Y.group, g.val *ᵥ x = x) ↔ ∀ σ, (Y.rho ℓ σ).val *ᵥ x = x := by
  constructor
  · exact fun hx σ => hx _ (Y.rho_mem_group ℓ σ)
  · intro hx
    rw [← h.etGroup_eq ℓ]
    change Y.etGroup ℓ ≤ MulAction.stabilizer (GL n ℂ) x
    exact zSubgroupClosure_minimal (Set.range_subset_iff.mpr hx)
      (zClosed_stabilizer_vec x)

open Orbit MumfordTate.E

lemma IsOrbitBasis.span {e : n → ℤ} {d : ℕ} {B : Fin d → n → ℤ}
    (hb : IsOrbitBasis Y e B) (hy : IsAdic Y) {C : ℕ}
    (h : Small (adicHom Y) e C) (ℓ : Nat.Primes) :
    Submodule.span ℂ (Set.range (scalar n ℂ ∘ B)) =
      Submodule.span ℂ (Set.range fun σ => (Y.rho ℓ σ).val *ᵥ (Int.cast ∘ e)) := by
  obtain ⟨W,d,hw,-⟩ := h
  rw [← Submodule.spanMap_span_range (scalar n ℂ) B, hb.2, satOrbit_eq hw, scalar_over,
    ← hw.std_eq ℓ]
  simp only [← hy.adicHom_std]; rfl

namespace MatrixOrbit

/-- n columns, and an additional trivial summand. -/
def aux (Y : Sys K n) : Sys K ((n × n) ⊕ Unit) :=
  ((RSys.trivialSys K _ n).tens Y).sum (RSys.unit K _)

def encode {R : Type} [One R] (A : Matrix n n R) : (n × n) ⊕ Unit → R :=
  Sum.elim A.vec (fun _ => 1)

lemma encode_pow (ℓ : Nat.Primes) (σ) :
    ((aux Y).rho ℓ σ).val *ᵥ (Int.cast ∘ encode (1 : Matrix n n ℤ)) =
      encode (Y.rho ℓ σ).val := by
  rw [show (Int.cast ∘ encode (1 : Matrix n n ℤ)) = encode (1 : Matrix n n ℂ) by
    ext (t|u)
    · simp [encode, vec, Matrix.one_apply]
    · simp [encode]]
  rw [aux, RSys.sum_rho, RSys.tens_rho, RSys.unit_rho, RSys.trivialSys_rho,
    glSum_val, encode, fromBlocks_mulVec_sumElim_diag, glTens_val,
    Units.val_one, Units.val_one, one_mulVec, ← vec_mul_eq_mulVec, Matrix.mul_one, encode]

def row {R : Type} [AddGroup R] (z : (n × n) ⊕ Unit → R) (i : n) : n → R :=
  fun j => z (.inl (j,i)) - if i = j then z (.inr ()) else 0

def annihilator (x : n → ℂ) : Submodule ℂ ((n × n) ⊕ Unit → ℂ) where
  carrier := {z | ∀ i, row z i ⬝ᵥ x = 0}
  zero_mem' i := by rw [show row (0 : (n × n) ⊕ Unit → ℂ) i = 0 by ext; simp [row], zero_dotProduct]
  add_mem' {z w} hz hw i := by
    rw [show row (z+w) i = row z i + row w i by
      ext j; by_cases h : i = j <;> simp [row,h,add_sub_add_comm]]
    rw [add_dotProduct, hz, hw, add_zero]
  smul_mem' a z hz i := by
    rw [show row (a • z) i = a • row z i by
      ext j; by_cases h : i = j <;> simp [row,h,mul_sub]]
    rw [smul_dotProduct, hz, smul_zero]

lemma encode_annihilator (x : n → ℂ) (g : GL n ℂ) :
    encode g.val ∈ annihilator x ↔ g.val *ᵥ x = x := by
  change (∀ i, row _ i ⬝ᵥ x = 0) ↔ _
  rw [← sub_eq_zero]
  rw [← show (g.val - 1) *ᵥ x = g.val *ᵥ x - x by rw [sub_mulVec, one_mulVec],
    funext_iff]
  simp [row, encode, vec, mulVec, dotProduct, Matrix.one_apply]

variable {d : ℕ}

def system (B : Fin d → (n × n) ⊕ Unit → ℤ) : Matrix (Fin d × n) n ℤ :=
  of fun p => row (B p.1) p.2

lemma mem_ker (B : Fin d → (n × n) ⊕ Unit → ℤ) (x : n → ℂ) :
    x ∈ LinearMap.ker ((system B).map (Int.castRingHom ℂ)).mulVecLin ↔
      ∀ i, scalar _ ℂ (B i) ∈ annihilator x := by
  rw [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Prod.forall]
  change (∀ i j, _ ) ↔ ∀ i j, row _ j ⬝ᵥ x = 0
  simp [mulVec, system, dotProduct, row, scalar]

lemma system_correct [NumberField K] {C} {B : Fin d → (n × n) ⊕ Unit → ℤ}
    (hb : IsOrbitBasis (aux Y) (encode 1) B)
    (hy : Y.ComparisonResults) (ha : IsAdic (aux Y))
    (hc : Small (adicHom (aux Y)) (encode 1) C) (x : n → ℂ) :
    (∀ g ∈ Y.group, g.val *ᵥ x = x) ↔
    x ∈ LinearMap.ker ((system B).map (Int.castRingHom ℂ)).mulVecLin := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [fixed_iff hy ℓ, mem_ker]
  trans Set.range (scalar _ ℂ ∘ B) ⊆ (annihilator x : Set _)
  swap
  · exact Set.range_subset_iff
  rw [← Submodule.span_le, hb.span ha hc ℓ, Submodule.span_le, Set.range_subset_iff]
  simp only [encode_pow, SetLike.mem_coe, encode_annihilator]

end MatrixOrbit

/-! ## Computing arithmetic invariants -/

class Arithmetic : Prop where
  fixed : CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : Sys K n),
      Basic Y ⟶ₚ StaticFin n ⟶ₚ getFixedBasis Y.group)

lemma FixedBasis.rank {H : Subgroup (GL n ℂ)} {d : ℕ}
    {v : Fin d → n → ℤ} (h : FixedBasis H v) :
    d ≤ Fintype.card n := by
  simpa using h.independent.fintype_card_le_finrank

open MatrixOrbit AlgebraicNumbers

theorem Arithmetic.of_hypotheses (G : MumfordTate.G.TheoremG)
    [LatticePT] [Orbit.BoundPT] [Recover] [Marked.Core] [PTCore] :
    Arithmetic := by
  constructor
  pt_intro K _ n _ _ _ Y hY _
  let z := encode (1 : Matrix n n ℤ)
  pt_have : Get z
  · unfold z encode vec
    simp only [Matrix.one_apply]
    pt (eta)
  pt_auto pt_have := PTCore.access K n Y
  pt_have ha : Basic (aux Y)
  · unfold aux; pt
  pt_auto pt_obtain B hb := Recover.basis K _ (aux Y) z
  pt_auto pt_obtain C hc := Linear.smallPT K _ (aux Y) z
  pt_have : Get (system B.2)
  · unfold system MatrixOrbit.row; pt
  pt_auto pt_obtain b hk := LatticePT.kernel _ _ (system B.2)
  have hv := fixedBasis_of_kernel (system_correct hb (comparison G hY.proof)
    (adic G ha.proof) hc) hk.1 hk.2
  pt_use b.1
  pt_use b.2
  pt_split
  · pt_split
    · pt_apply static_fixed
      · pt
      pt_use Fintype.card n
      pt_split
      · pt!
      · exact hv.rank
    · pt
  · exact hv

namespace Four

open IntermediateField

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- Residual representation. -/
def residual (Y : Sys K n) : GK K →* GL n (ZMod 4) :=
  (GeneralLinearGroup.map (ZHat.mod 4)).comp (adicHom Y)

variable [NumberField K]

/-- The component map factors through the residual action at level four.
We will also use this to bound the number of labels. -/
theorem ker (h : Y.ComparisonResults) (ha : IsAdic Y)
    (σ : GK K) (he : residual Y σ = 1) :
    σ.val ∈ GK Y.componentField := by
  let g := GeneralLinearGroup.map (ZHat.proj two) (adicHom Y σ)
  have hm : GeneralLinearGroup.map (PadicInt.toZModPow 2) g = 1 := by
    trans residual Y σ
    · exact Units.ext (Matrix.ext fun _ _ => (ZHat.mod_prime_pow two 2 _).symm)
    · exact he
  rw [← h.components.kernel two, h.mt_eq]
  have hmem := Y.rho_mem_group two σ
  rw [← ha.adicHom_std] at hmem ⊢
  exact cong_mem_component Y.zClosed_group (Arith.Local.stdEmbInt 2) g hmem hm

lemma component_le (h : Y.ComparisonResults) (ha : IsAdic Y)
    {θ : qbar} {s} (ht : GalTable K (fun σ => (residual Y σ).val) θ s) :
    Y.componentField ≤ ℚ⟮(θ : ℂ)⟯ := by
  let := h.components.numberField
  let := nf_theta θ
  apply (GK_le_iff _ _).mp
  intro σ hσ
  apply ker h ha ⟨σ, GK_antitone ht.le hσ⟩
  rw [← (residual Y).map_one]
  exact Units.ext (ht.factors _ _ (((mem_GK _).mp hσ) θ (mem_adjoin_simple_self _ _)))

end Four

/-- Base change criterion (cf. old AnchorComponent). -/
lemma shrunk [NumberField K] (G : MumfordTate.G.TheoremG)
    (hy : Geometric Deep.comparisonPP K Y)
    {E : IntermediateField ℚ ℂ} [NumberField E]
    (he : Y.componentField ≤ E) : Shrunk Y E := by
  have h := G.comparison.comparison Y hy
  refine ⟨inferInstance, Y.le_componentField.trans he, he, fun k =>
    le_antisymm ?_ ((Y.base k).mt_le_group RI.hod)⟩
  have hb := G.comparison.comparison _ (G.comparison.base hy k)
  rw [← hb.etGroup_eq Four.two]
  apply zSubgroupClosure_minimal _ (Y.zClosed_mt RI.hod)
  rintro _ ⟨σ,rfl⟩
  rw [RSys.base_rho]
  exact (h.components.kernel ..).mpr (GK_antitone he σ.prop)

open IntermediateField

lemma shrinkPT (G : MumfordTate.G.TheoremG) [Marked.Core] [PTCore] [Level.API] :
    CanPT (
    ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] (Y : Sys K n),
      Basic Y ⟶ₚ FINDP E, Shrunk Y E) := by
  pt_intro K _ n _ _ Y h
  pt_auto pt_have := PTCore.access K n Y
  let := finiteRep n
  pt_auto pt_have := finiteRep_good n pt_fst
  pt_auto pt_obtain t ht := Level.API.level K n Y 4
  let := nf_theta t.1
  pt_use ℚ⟮(t.1 : ℂ)⟯
  · pt_use (t.1 : ℂ)
    · pt_change Get t.1
      pt
    · rfl
  · exact shrunk G (basic_geometric h.proof)
      (Four.component_le (comparison G h.proof) (adic G h.proof) ht)

theorem Early.of_hypotheses (G : MumfordTate.G.TheoremG) [Marked.Core] [PTCore] [Level.API]
    [Arithmetic] : Early where
  shrink := shrinkPT G
  arithmetic := Arithmetic.fixed
  geometric := by
    pt_intro K _ n _ _ _ Y _ _
    pt_auto pt_obtain E he := (shrinkPT G) K n Y
    let := he.1
    rw [← he.2.2.2 he.2.1]
    pt_apply Arithmetic.fixed <;> pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction
