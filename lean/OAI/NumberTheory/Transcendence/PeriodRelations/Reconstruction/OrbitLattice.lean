module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Algorithms

public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Linear
public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.OrbitSpan
public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Parameters
public import OAI.NumberTheory.Transcendence.PeriodRelations.Level.Algorithm
public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.Galois
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Representations
public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.LinearAlgebra
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Modular

/-!
# Computing orbit spans via integral linear algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

open Polytime Marked Matrix MumfordTate

open AlgebraicNumbers Linear in
/-- Integer LA used here: kernel basis; approximate short generators. -/
class LatticePT : Prop where
  kernel : CanPT (ALLP (m n : Type) [PRep m] [PRep n] [Fintype m] [Fintype n],
    EnumP m ⟶ₚ EqP m ⟶ₚ EnumP n ⟶ₚ EqP n ⟶ₚ INPUTP A : Matrix m n ℤ,
    FINDP b : Σ d, Fin d → n → ℤ,
      LinearIndependent ℤ b.2 ∧
      Submodule.span ℤ (Set.range b.2) = LinearMap.ker A.mulVecLin)
  short : ∃ k : ℕ → ℕ, CanPT (ALLP (n : Type) [PRep n] [Fintype n],
    StaticFin n ⟶ₚ ALLP B : ℕ, Bits B ⟶ₚ INPUTP (d : ℕ) (b : Fin d → n → ℤ),
    let L := Submodule.span ℤ (Set.range b)
    FINDP s : Finset (n → ℤ),
      (∀ x ∈ s, x ∈ L ∧ Tiny (k (Fintype.card n) * B) x) ∧
      (∀ x ∈ L, Tiny B x → x ∈ Submodule.span ℤ (s : Set (n → ℤ))))

namespace Linear

/-! ## Congruences as kernel -/

section

open Classical AlgebraicNumbers

variable {n : Type} [Fintype n]

/-- A finite family of congruences on dot products. -/
def Test (r : Finset (ℤ × (n → ℤ))) (x : n → ℤ) : Prop :=
  ∀ i ∈ r, i.1 ∣ i.2 ⬝ᵥ x

variable (r : Finset (ℤ × (n → ℤ)))

def expand : Matrix r (n ⊕ r) ℤ :=
  of fun i => Sum.elim i.val.2 fun j => if i = j then -i.val.1 else 0

omit [Fintype n] in
def restrict : (n ⊕ r → ℤ) →ₗ[ℤ] (n → ℤ) where
  toFun v := v ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma expand_ker (y) : y ∈ LinearMap.ker (expand r).mulVecLin ↔
    ∀ i : r, i.val.2 ⬝ᵥ restrict r y = i.val.1 * y (.inr i) := by
  simp only [LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply,
    mulVec, dotProduct, Fintype.sum_sum_type, expand, of_apply, Sum.elim_inl, Sum.elim_inr,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_mul,
    ← sub_eq_add_neg, sub_eq_zero]
  rfl

lemma test_iff (x) : Test r x ↔
    x ∈ (LinearMap.ker (expand r).mulVecLin).map (restrict r) := by
  constructor
  · intro h
    choose b hb using fun i : r => h i.val i.prop
    refine ⟨Sum.elim x b, (expand_ker r _).mpr hb, rfl⟩
  · rintro ⟨y,hy,rfl⟩ i hi
    exact ⟨_, (expand_ker r _).mp hy ⟨i,hi⟩⟩

lemma congruencePT [LatticePT] :
    CanPT (ALLP (n : Type) [PRep n] [Fintype n],
      EnumP n ⟶ₚ EqP n ⟶ₚ INPUTP r,
      FINDP b : Σ d, Fin d → n → ℤ,
        ∀ x, Test r x ↔ x ∈ Submodule.span ℤ (Set.range b.2)) := by
  pt_intro n _ _ _ _ r
  pt_have : Get (expand r)
  · unfold expand
    pt (eta)
  pt_auto pt_obtain b hb := LatticePT.kernel _ _ (expand r)
  pt_use ⟨b.1, fun i j => b.2 i (.inl j)⟩
  · pt
  · intro x
    rw [test_iff, ← hb.2, Submodule.map_span, ← Set.range_comp]
    rfl

end

/-! ## Generating the congruences -/

open AlgebraicNumbers

section

open Classical

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable (Y : Sys K n)

def matrices (m : ℕ) [NeZero m] : Finset (Matrix n n (ZMod m)) :=
  (Set.toFinite (Set.range fun g => (adicHom Y g).val.map (ZHat.mod m))).toFinset

lemma matricesPT [Level.API] : CanPT (ALLP
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [PRep n]
    (Y : Sys K n) (m : ℕ) [NeZero m],
    StaticFin n ⟶ₚ Basic Y ⟶ₚ Get m ⟶ₚ Get (matrices Y m)) := by
  pt_intro K _ n _ _ _ Y m _ _ _ _
  pt_auto pt_have := Level.API.level K n Y m
  pt_auto pt_obtain s hs := galRep.range K _ (fun g => (adicHom Y g).val.map (ZHat.mod m))
  pt_via s
  · pt
  · apply Finset.coe_injective
    exact hs.trans (Set.Finite.coe_toFinset _).symm

variable (e : n → ℤ)

def testPair (m : ℕ) (A : Matrix n n (ZMod m)) : ℤ × (n → ℤ) :=
  (m, fun j => ((A *ᵥ (fun i => (e i : ZMod m))) j).cast)

def tests (N : ℕ) : Finset (ℤ × (n → ℤ)) :=
  Finset.univ.biUnion (fun i : Fin N =>
    (matrices Y (i.val+1)).image (testPair e (i.val+1)))

omit [DecidableEq n] in
lemma testPair_iff (m : ℕ) (A : Matrix n n (ZMod m)) (x : n → ℤ) :
    (testPair e m A).1 ∣ (testPair e m A).2 ⬝ᵥ x ↔
    (A *ᵥ (Int.cast ∘ e)) ⬝ᵥ (Int.cast ∘ x) = 0 := by
  simp [testPair, ← ZMod.intCast_zmod_eq_zero_iff_dvd, dotProduct, Function.comp_def]

lemma tests_iff (N : ℕ) (x : n → ℤ) :
    Test (tests Y e N) x ↔ Pass (adicHom Y) e N x := by
  constructor
  · intro ht m hm h g
    have hm' := NeZero.ne m
    cases m with
    | zero => contradiction
    | succ m =>
      rw [← testPair_iff]
      refine ht _ (Finset.mem_biUnion.mpr ⟨⟨m,h⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩)
      exact (Set.Finite.mem_toFinset _).mpr ⟨g,rfl⟩
  · intro hp i hi
    obtain ⟨m,-,hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨g,rfl⟩ := (Set.Finite.mem_toFinset _).mp hA
    rw [testPair_iff]
    exact hp _ m.isLt g

end

lemma testsPT [Level.API] : CanPT (ALLP
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [PRep n]
    (Y : Sys K n),
    StaticFin n ⟶ₚ Basic Y ⟶ₚ INPUTP e N, Get (tests Y e N)) := by
  unfold tests testPair
  pt [matricesPT]

/-! ## Orbit data -/

open Orbit

lemma smallPT [Orbit.BoundPT] : CanPT (ALLP
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [PRep n]
    (Y : Sys K n),
    StaticFin n ⟶ₚ Basic Y ⟶ₚ INPUTP e,
    SOMEP B, Ensure (Small (adicHom Y) e B) (Bits B)) := by
  pt_intro K _ n _ _ _ Y _ _ e
  pt_auto pt_obtain X c h := BoundPT.params K n Y
  let Z := Finset.univ.sup (fun i => (e i).natAbs.size)
  pt_use 2^((X+Z)^c)
  pt_split
  · pt [nat_pow_static]
  · exact h Z e fun i => (Nat.size_le.mp
      (Finset.le_sup (f := fun i => (e i).natAbs.size) (Finset.mem_univ i))).le

end Linear

/-- Internal reconstruction of the orbit lattice. -/
class Recover : Prop where
  basis : CanPT (ALLP
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [PRep n]
    (Y : Sys K n),
    StaticFin n ⟶ₚ Basic Y ⟶ₚ INPUTP e,
    FINDP b : Σ d, Fin d → n → ℤ, IsOrbitBasis Y e b.2)

open AlgebraicNumbers Linear

theorem Recover.of_hypotheses [LatticePT] [Level.API] [Orbit.BoundPT] : Recover := by
  obtain ⟨k, hk⟩ := LatticePT.short
  constructor
  pt_intro K _ n _ _ _ Y _ _ e
  pt_auto pt_obtain B hB := smallPT K n Y e
  let C := k (Fintype.card n) * B
  let N := cutoff (Fintype.card n) B C
  pt_have : Get N
  · pt_have : Get (k (Fintype.card n))
    · pt_apply thawN
      pt!
    unfold N cutoff C
    pt
  pt_auto pt_have := testsPT K n Y e N
  pt_auto pt_obtain b hb := congruencePT n (tests Y e N)
  simp only [tests_iff] at hb
  pt_auto pt_obtain s hs := hk n B b.1 b.2

  pt_auto pt_obtain c hc := LatticePT.kernel s n (of fun i => i.val)
  pt_use c
  · pt
  · refine ⟨hc.1, hc.2.trans (recover hB C Subtype.val ?_ ?_).symm⟩
    · intro i
      exact ⟨(hb _).mpr (hs.1 _ i.prop).1, (hs.1 _ i.prop).2⟩
    · intro x hp ht
      rw [Subtype.range_coe_subtype]
      exact hs.2 x ((hb _).mp hp) ht

open External

theorem ReconstructSpan.of_hypotheses [PTCore] [RootFinder] [Recover] : ReconstructSpan := by
  intro F
  externalize
  pt_intro K _ θ h p e _
  pt_auto pt_have := RootFinder.decodeRoot θ
  pt_auto pt_have := (PTCore.input F) K θ h p
  pt_have : Get p.rank
  · pt [thawN]
  pt_have : Get e
  · pt_apply array_table
    pt
  pt_auto pt_obtain b hb := Recover.basis K _ p.sys e
  pt_use b.1
  pt_use b.2
  pt_split
  · pt
  · exact hb

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction
