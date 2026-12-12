module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Residue theorem by finite-rank trace

For rings R over a field k with fraction field F and all nonzero elements
generating ideals of finite codimension, we construct residue functionals.
Model multiplication by f on Q = F/R by
a Toeplitz operator T(f) (first lift linearly to F, multiply,
then project). This respects multiplication up to finite-rank errors as
denominators generate ideals of finite codimension.

Define Res(a db) to be the trace of T(b) T(a) - T(a) T(b). Leibniz
follows because altering an entry of a commutator by a finite-rank
operator does not change the commutator trace. If b is in R and nonzero, T(b)
is surjective with right inverse T(1/b), and Res(db/b) thus computes
the index (dimension of the kernel = dim R/(b)).

For a family of such rings with finite principal parts property, suppose
the natural map h : F → ⨁ Q is Fredholm (as on a proper curve). Then h
intertwines multiplication with ⨁ T up to finite-rank error. Thus
commutator traces vanish globally since the multiplication operators
commute exactly (`charge_zero`). This proves vanishing of the sum of
residues.

This is a variant of Tate's proof of the residue theorem; we work
purely algebraically and avoid traces of more general finite-potent
operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.NumericalDimension

variable {k M N P : Type} [Field k]
variable [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

def FiniteRank (f : M →ₗ[k] N) : Prop := FiniteDimensional k (LinearMap.range f)

namespace FiniteRank

variable {f g : M →ₗ[k] N}

theorem pre (hf : FiniteRank f) (h : P →ₗ[k] M) : FiniteRank (f ∘ₗ h) := by
  unfold FiniteRank at hf ⊢
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range ..)

theorem post (hf : FiniteRank f) (h : N →ₗ[k] P) : FiniteRank (h ∘ₗ f) := by
  unfold FiniteRank at hf ⊢
  rw [LinearMap.range_comp]; infer_instance

theorem add (hf : FiniteRank f) (hg : FiniteRank g) : FiniteRank (f + g) := by
  unfold FiniteRank at hf hg ⊢
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le ..)

theorem neg (hf : FiniteRank f) : FiniteRank (-f) := by
  exact hf.post (-LinearMap.id)

theorem sub (hf : FiniteRank f) (hg : FiniteRank g) : FiniteRank (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem zero : FiniteRank (0 : M →ₗ[k] N) := by rw [FiniteRank, LinearMap.range_zero]; infer_instance

theorem sum {I : Type} (s : Finset I) (f : I → M →ₗ[k] N) (hf : ∀ i, FiniteRank (f i)) :
    FiniteRank (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s h ih => rw [Finset.sum_insert h]; exact (hf i).add ih

theorem of_range_le {W : Submodule k N} [FiniteDimensional k W] (h : LinearMap.range f ≤ W) :
    FiniteRank f :=
  Submodule.finiteDimensional_of_le h

theorem of_source [FiniteDimensional k M] : FiniteRank f := by unfold FiniteRank; infer_instance

end FiniteRank

/-- Arbitrary linear extension of the finite-rank trace. -/
theorem trace_exists :
    ∃ τ : (M →ₗ[k] M) →ₗ[k] k, ∀ (v : M) (f : M →ₗ[k] k), τ (f.smulRight v) = f v := by
  classical
  let I := Module.Free.ChooseBasisIndex k M
  let b : Module.Basis I k M := Module.Free.chooseBasis k M
  obtain ⟨l, hl⟩ := (Finsupp.lcoeFun : (I →₀ k) →ₗ[k] _).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  let diag : (M →ₗ[k] M) →ₗ[k] (I → k) := LinearMap.pi fun i => b.coord i ∘ₗ LinearMap.applyₗ (b i)
  let sum := Finsupp.linearCombination k (fun _ : I => (1 : k))
  let τ := sum ∘ₗ l ∘ₗ diag
  suffices ∀ f : M →ₗ[k] k, τ ∘ₗ f.smulRightₗ = f from
    ⟨τ, fun v f => DFunLike.congr_fun (this f) v⟩
  intro f
  refine b.ext fun i => ?_
  change sum (l (diag (f.smulRight (b i)))) = f (b i)
  have e : diag (f.smulRight (b i)) = Finsupp.lcoeFun (R := k) (Finsupp.single i (f (b i))) := by
    funext j
    change b.coord j (f (b j) • b i) = Finsupp.single i (f (b i)) j
    by_cases hij : i = j <;> simp [hij]
  rw [e, ← LinearMap.comp_apply l, hl]
  simp [sum]

def tr : (M →ₗ[k] M) →ₗ[k] k := trace_exists.choose

theorem tr_rank_one (f : M →ₗ[k] k) (v : M) : tr (f.smulRight v) = f v :=
  trace_exists.choose_spec v f

/-- Compute on an operator factored through a finite-dimensional space. -/
theorem tr_via {I : Type} [Fintype I] (b : Module.Basis I k P) (f : P →ₗ[k] M) (g : M →ₗ[k] P) :
    tr (f ∘ₗ g) = ∑ i, b.coord i (g (f (b i))) := by
  have : f ∘ₗ g = ∑ i, (b.coord i ∘ₗ g).smulRight (f (b i)) := by
    ext x
    rw [LinearMap.sum_apply]
    simpa only [LinearMap.comp_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply,
      map_sum, map_smul] using congrArg f (b.sum_repr (g x)).symm
  rw [this, map_sum]
  simp only [tr_rank_one, LinearMap.comp_apply]

theorem tr_cyclic {f : M →ₗ[k] N} (hf : FiniteRank f) (g : N →ₗ[k] M) :
    tr (f ∘ₗ g) = tr (g ∘ₗ f) := by
  unfold FiniteRank at hf
  let b := Module.finBasis k (LinearMap.range f)
  exact (tr_via b (LinearMap.range f).subtype (f.rangeRestrict ∘ₗ g)).trans
    (tr_via b (g ∘ₗ (LinearMap.range f).subtype) f.rangeRestrict).symm

def charge (A B : M →ₗ[k] M) : k := tr (B ∘ₗ A) - tr (A ∘ₗ B)

theorem charge_congr {A A' B B' : M →ₗ[k] M} (ha : FiniteRank (A - A')) (hb : FiniteRank (B - B')) :
    charge A B = charge A' B' := by
  have a := tr_cyclic ha B
  have b := tr_cyclic hb A'
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_sub] at a b
  unfold charge
  rw [sub_eq_sub_iff_sub_eq_sub] at a b
  exact Eq.trans (by simpa using congrArg Neg.neg a) b

private theorem charge_factor_zero
    (A B : M →ₗ[k] M) (h : M →ₗ[k] N) (g : N →ₗ[k] M)
    (hg : FiniteRank (g ∘ₗ h - LinearMap.id)) (comm : A ∘ₗ B = B ∘ₗ A) :
    charge (h ∘ₗ A ∘ₗ g) (h ∘ₗ B ∘ₗ g) = 0 := by
  let D := g ∘ₗ h - LinearMap.id
  have w (P Q : M →ₗ[k] M) :
      tr ((h ∘ₗ P ∘ₗ g) ∘ₗ (h ∘ₗ Q ∘ₗ g)) =
      (tr ((D ∘ₗ Q) ∘ₗ (D ∘ₗ P)) + tr (D ∘ₗ (Q ∘ₗ P))) +
        tr (h ∘ₗ (P ∘ₗ Q) ∘ₗ g) := by
    have e : g ∘ₗ h = D + LinearMap.id := (sub_add_cancel ..).symm
    change tr ((h ∘ₗ P) ∘ₗ ((g ∘ₗ h) ∘ₗ Q ∘ₗ g)) = _
    rw [e, LinearMap.add_comp, LinearMap.comp_add, map_add]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [← tr_cyclic (show FiniteRank (D ∘ₗ Q ∘ₗ g) from hg.pre _)]
    change tr ((D ∘ₗ Q) ∘ₗ ((g ∘ₗ h) ∘ₗ P)) = _
    rw [e, LinearMap.add_comp, LinearMap.comp_add, map_add]
    rfl
  rw [charge, w, w, comm, tr_cyclic (show FiniteRank (D ∘ₗ A) from hg.pre _), sub_self]

theorem charge_zero
    (A B : M →ₗ[k] M) (A' B' : N →ₗ[k] N)
    (h : M →ₗ[k] N) [FiniteDimensional k (LinearMap.ker h)]
    [FiniteDimensional k (N ⧸ LinearMap.range h)]
    (ha : FiniteRank (A' ∘ₗ h - h ∘ₗ A)) (hb : FiniteRank (B' ∘ₗ h - h ∘ₗ B))
    (comm : A ∘ₗ B = B ∘ₗ A) :
    charge A' B' = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : N →ₗ[k] M, h ∘ₗ g ∘ₗ h = h := by
    obtain ⟨p, hp⟩ := (LinearMap.range h).subtype.exists_leftInverse_of_injective (by simp)
    obtain ⟨s, hs⟩ := h.rangeRestrict.exists_rightInverse_of_surjective (by simp)
    refine ⟨s ∘ₗ p, ?_⟩
    let i := (LinearMap.range h).subtype
    change i ∘ₗ (h.rangeRestrict ∘ₗ s) ∘ₗ (p ∘ₗ (LinearMap.range h).subtype) ∘ₗ h.rangeRestrict = _
    rw [hp, hs]; rfl
  have eg : FiniteRank (g ∘ₗ h - LinearMap.id) := by
    apply FiniteRank.of_range_le (W := LinearMap.ker h)
    rw [LinearMap.range_le_ker_iff, LinearMap.comp_sub, LinearMap.comp_id, hg, sub_self]
  have eh : FiniteRank (LinearMap.id - h ∘ₗ g) := by
    have k : LinearMap.range h ≤ LinearMap.ker (LinearMap.id - h ∘ₗ g) := by
      rw [LinearMap.range_le_ker_iff, LinearMap.sub_comp, LinearMap.id_comp,
        LinearMap.comp_assoc, hg, sub_self]
    exact (FiniteRank.of_source (f := (LinearMap.range h).liftQ _ k)).pre (LinearMap.range h).mkQ
  have near (A A') (z : FiniteRank (A' ∘ₗ h - h ∘ₗ A)) : FiniteRank (A' - h ∘ₗ A ∘ₗ g) := by
    have := (eh.post A').add (z.pre g)
    rw [LinearMap.comp_sub, LinearMap.comp_id, LinearMap.sub_comp, LinearMap.comp_assoc g h A',
      sub_add_sub_cancel] at this
    exact this
  exact (charge_congr (near _ _ ha) (near _ _ hb)).trans (charge_factor_zero A B h g eg comm)

def chargeLin (B : M →ₗ[k] M) : (M →ₗ[k] M) →ₗ[k] k where
  toFun A := charge A B
  map_add' A C := by simp only [charge, LinearMap.comp_add, LinearMap.add_comp, map_add]; abel
  map_smul' r A := by simp [charge, LinearMap.smul_comp, LinearMap.comp_smul, mul_sub]

variable {F : Type} [Field F] [Algebra k F]

theorem residue_exists (T : F →ₗ[k] M →ₗ[k] M) (one : T 1 = LinearMap.id)
    (mul : ∀ a b, FiniteRank (T (a*b) - T a ∘ₗ T b)) :
    ∃ r : Ω[F⁄k] →ₗ[k] k, ∀ a b, r (a • KaehlerDifferential.D k F b) = charge (T a) (T b) := by
  let : Module F (F →ₗ[k] k) := {
    smul := fun a w => w ∘ₗ LinearMap.mulRight k a
    one_smul := by intro w; ext b; change w (b*1) = _; rw [mul_one]
    mul_smul := by intro a c w; ext b; change w (b*(a*c)) = w (b*a*c); rw [mul_assoc]
    smul_zero := by intros; rfl
    smul_add := by intros; rfl
    add_smul := by intro a c w; ext b; change w (b*(a+c)) = w (b*a) + w (b*c); rw [mul_add, map_add]
    zero_smul := by intro w; ext b; change w (b*0) = 0; rw [mul_zero, map_zero]
  }
  let : IsScalarTower k F (F →ₗ[k] k) := by
    constructor
    intro c a w
    ext b
    change w (b * (c • a)) = c • w (b * a)
    rw [mul_smul_comm, map_smul]
  let d : Derivation k F (F →ₗ[k] k) := {
    toFun := fun b => chargeLin (T b) ∘ₗ T
    map_add' := by
      intro b c; ext a
      change charge (T a) (T _) = charge (T a) (T _) + charge (T a) (T _)
      simp only [map_add, charge, LinearMap.add_comp, LinearMap.comp_add]
      abel
    map_smul' := by
      intro c b; ext a
      change charge (T a) (T _) = c • charge (T a) (T b)
      simp [charge, LinearMap.smul_comp, LinearMap.comp_smul, mul_sub]
    map_one_eq_zero' := by
      ext a
      change charge (T a) (T 1) = 0
      simp [one, charge]
    leibniz' := by
      intro b c; ext a
      change charge (T a) (T (b*c)) = charge (T (a*b)) (T c) + charge (T (a*c)) (T b)
      have refl A : FiniteRank (A-A : M →ₗ[k] M) := by rw [sub_self]; exact FiniteRank.zero
      rw [charge_congr (refl _) (mul b c), charge_congr (mul a b) (refl _),
        mul_comm a c, charge_congr (mul c a) (refl _)]
      simp only [charge, LinearMap.comp_assoc]; abel
  }
  refine ⟨LinearMap.applyₗ 1 ∘ₗ (d.liftKaehlerDifferential.restrictScalars k), fun a b => ?_⟩
  change (d.liftKaehlerDifferential (a • KaehlerDifferential.D k F b)) 1 = _
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  change charge (T (1 * a)) (T b) = _
  rw [one_mul]

theorem charge_surj (A B : M →ₗ[k] M) (h : B ∘ₗ A = LinearMap.id)
    [FiniteDimensional k (LinearMap.ker B)] :
    charge A B = Module.finrank k (LinearMap.ker B) := by
  rw [charge, h, ← map_sub]
  let K := LinearMap.ker B
  let p := LinearMap.codRestrict K (LinearMap.id - A ∘ₗ B) (by
    intro x
    change B (x - A (B x)) = 0
    rw [map_sub, ← LinearMap.comp_apply B A, h, LinearMap.id_apply, sub_self])
  change tr (K.subtype ∘ₗ p) = _
  have hp (x : K) : p (K.subtype x) = x := by
    apply Subtype.ext
    change x.val - A (B x.val) = _
    rw [show B x.val = 0 from x.property, map_zero, sub_zero]
  rw [tr_via (Module.finBasis k K)]
  simp only [hp, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

/-- The data and properties we use of each local ring on an integral projective curve. -/
structure Local (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra k R]
  j : R →ₐ[k] F
  inj : Function.Injective j
  den (x : F) : ∃ s : R, s ≠ 0 ∧ j s * x ∈ Set.range j
  fin (s : R) (h : s ≠ 0) : FiniteDimensional k (R ⧸ Ideal.span {s})

attribute [instance] Local.commRing Local.algebra

namespace Local

variable (L : Local k F)

abbrev Q := F ⧸ LinearMap.range L.j.toLinearMap

def q : F →ₗ[k] L.Q := Submodule.mkQ _

theorem q_zero (x : F) : L.q x = 0 ↔ x ∈ Set.range L.j := (Submodule.Quotient.mk_eq_zero _)

def lift : L.Q →ₗ[k] F :=
  (L.q.exists_rightInverse_of_surjective (by simp [q])).choose

theorem lift_spec (x) : L.q (L.lift x) = x :=
  DFunLike.congr_fun ((L.q.exists_rightInverse_of_surjective (by simp [q])).choose_spec) x

/-- Operators on principal parts: choose an arbitrary linear lift,
multiply and then project. -/
def T : F →ₗ[k] L.Q →ₗ[k] L.Q where
  toFun f := L.q ∘ₗ LinearMap.mulLeft k f ∘ₗ L.lift
  map_add' := by intro f g; ext; simp [add_mul]
  map_smul' := by intro c f; ext; simp

theorem T_apply (f : F) (x) : L.T f x = L.q (f * L.lift x) := rfl

theorem T_one : L.T 1 = LinearMap.id := by
  apply LinearMap.ext; intro x
  rw [T_apply, one_mul, lift_spec, LinearMap.id_apply]

theorem T_q (s : L.R) (x : F) :
    L.T (L.j s) (L.q x) = L.q (L.j s * x) := by
  obtain ⟨y, hy⟩ := (L.q_zero (L.lift (L.q x) - x)).mp (by rw [map_sub, lift_spec, sub_self])
  rw [T_apply, ← sub_eq_zero, ← map_sub, ← mul_sub, ← hy, ← map_mul]
  exact (L.q_zero _).mpr ⟨_, rfl⟩

theorem T_mul (s : L.R) (x : F) :
    L.T (L.j s) ∘ₗ L.T x = L.T (L.j s * x) := by
  apply LinearMap.ext; intro y
  rw [LinearMap.comp_apply, T_apply L x, T_q, T_apply, mul_assoc]

theorem ker_T (s : L.R) (h : s ≠ 0) :
    Nonempty ((L.R ⧸ Ideal.span {s}) ≃ₗ[k] LinearMap.ker (L.T (L.j s))) := by
  have ne : L.j s ≠ 0 := (map_ne_zero_iff _ L.inj).mpr h
  let K := LinearMap.ker (L.T (L.j s))
  let f : L.R →ₗ[k] K := LinearMap.codRestrict _
    (L.q ∘ₗ LinearMap.mulLeft k (L.j s)⁻¹ ∘ₗ L.j.toLinearMap) (by
      intro x
      change L.T (L.j s) (L.q ((L.j s)⁻¹ * L.j x)) = 0
      rw [T_q, mul_inv_cancel_left₀ ne]
      exact (L.q_zero _).mpr ⟨_, rfl⟩)
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨y, e⟩ := (L.q_zero (L.j s * L.lift x)).mp (by
      rw [← T_q, lift_spec]; exact x.property)
    refine ⟨y, Subtype.ext ?_⟩
    change L.q ((L.j s)⁻¹ * L.j y) = _
    rw [e, inv_mul_cancel_left₀ ne, lift_spec]
  let I := (Ideal.span {s}).restrictScalars k
  have e : I = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change x ∈ Ideal.span {s} ↔ L.q ((L.j s)⁻¹ * L.j x) = 0
    rw [Ideal.mem_span_singleton, q_zero]
    constructor
    · rintro ⟨y, rfl⟩
      rw [map_mul, inv_mul_cancel_left₀ ne]
      exact ⟨_, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, L.inj (by rw [map_mul, hy, mul_inv_cancel_left₀ ne])⟩
  change Nonempty ((L.R ⧸ I) ≃ₗ[k] _)
  rw [e]
  exact ⟨f.quotKerEquivOfSurjective surj⟩

theorem finite_ker (s : L.R) (h : s ≠ 0) :
    FiniteDimensional k (LinearMap.ker (L.T (L.j s))) := by
  have := L.fin s h
  exact Module.Finite.equiv (L.ker_T s h).some

theorem defect_q (a : F) :
    FiniteRank (L.T a ∘ₗ L.q - L.q ∘ₗ LinearMap.mulLeft k a) := by
  obtain ⟨s, h, t, e⟩ := L.den a
  have := L.finite_ker s h
  apply FiniteRank.of_range_le (W := LinearMap.ker (L.T (L.j s)))
  rintro _ ⟨x, rfl⟩
  change L.T (L.j s) (L.T a (L.q x) - L.q (a * x)) = 0
  rw [map_sub, T_q, ← LinearMap.comp_apply, T_mul, ← mul_assoc, ← e, T_q, sub_self]

theorem defect (a b : F) :
    FiniteRank (L.T (a*b) - L.T a ∘ₗ L.T b) := by
  obtain ⟨s, h, t, e⟩ := L.den a
  have := L.finite_ker s h
  apply FiniteRank.of_range_le (W := LinearMap.ker (L.T (L.j s)))
  rw [LinearMap.range_le_ker_iff, LinearMap.comp_sub, T_mul, ← LinearMap.comp_assoc,
    T_mul, ← mul_assoc, ← e, T_mul, sub_self]

def res : Ω[F⁄k] →ₗ[k] k := (residue_exists L.T L.T_one L.defect).choose

theorem res_apply (a b) :
    L.res (a • KaehlerDifferential.D k F b) = charge (L.T a) (L.T b) :=
  (residue_exists L.T L.T_one L.defect).choose_spec a b

theorem res_of_regular {a b : F} (ha : a ∈ Set.range L.j) (hb : b ∈ Set.range L.j) :
    L.res (a • KaehlerDifferential.D k F b) = 0 := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
  rw [res_apply, charge, T_mul, T_mul, mul_comm, sub_self]

theorem res_dlog (s : L.R) (h : s ≠ 0) :
    L.res ((L.j s)⁻¹ • KaehlerDifferential.D k F (L.j s)) =
      Module.finrank k (L.R ⧸ Ideal.span {s}) := by
  have := L.finite_ker s h
  have ne : L.j s ≠ 0 := (map_ne_zero_iff _ L.inj).mpr h
  rw [res_apply, charge_surj, (L.ker_T s h).some.finrank_eq]
  rw [T_mul, mul_inv_cancel₀ ne, T_one]

end Local

section Family

open Filter
open scoped Classical

variable {I : Type} (L : I → Local k F)
variable (cof : ∀ a : F, ∀ᶠ i in cofinite, a ∈ Set.range (L i).j)

def Parts := Π₀ i, (L i).Q
  deriving AddCommGroup, Module k

def pp (cof : ∀ a : F, ∀ᶠ i in cofinite, a ∈ Set.range (L i).j) : F →ₗ[k] Parts L where
  toFun a := ⟨fun i => (L i).q a, by
    have h : {i | (L i).q a ≠ 0}.Finite :=
      (cof a).mono fun i hi => ((L i).q_zero _).mpr hi
    exact Trunc.mk ⟨h.toFinset.val, fun i =>
      ((em ((L i).q a = 0)).imp id fun hi => h.mem_toFinset.mpr hi).symm⟩⟩
  map_add' a b := DFinsupp.ext fun i => map_add (L i).q a b
  map_smul' c a := DFinsupp.ext fun i => map_smul (L i).q c a

def proj (i : I) : Parts L →ₗ[k] (L i).Q := DFinsupp.lapply i
def inPart (i : I) : (L i).Q →ₗ[k] Parts L := DFinsupp.lsingle (R := k) (M := fun i => (L i).Q) i

theorem parts_ext {x y : Parts L} (h : ∀ i, proj L i x = proj L i y) : x = y :=
  DFinsupp.ext h

theorem proj_finite (x : Parts L) : ∀ᶠ i in cofinite, proj L i x = 0 := by
  let d : Π₀ i, (L i).Q := x
  exact show {i | d i ≠ 0}.Finite from
    d.support.finite_toSet.subset fun i hi => DFinsupp.mem_support_iff.mpr hi

private theorem blocks (s : Finset I) (f : M →ₗ[k] Parts L)
    (g : ∀ i, M →ₗ[k] (L i).Q)
    (hf : ∀ i x, proj L i (f x) = g i x)
    (hs : ∀ i ∉ s, g i = 0) :
    f = ∑ i ∈ s, inPart L i ∘ₗ g i := by
  apply LinearMap.ext
  intro x
  apply parts_ext
  intro i
  rw [hf, LinearMap.sum_apply, map_sum, Finset.sum_eq_single i]
  · symm; exact DFinsupp.single_eq_same (β := fun i => (L i).Q) (i := i)
  · intro j _ ne; exact DFinsupp.single_eq_of_ne ne.symm
  · intro hi; rw [hs i hi, LinearMap.comp_zero, LinearMap.zero_apply, map_zero]

def allT (a : F) : Parts L →ₗ[k] Parts L :=
  DFinsupp.mapRange.linearMap fun i => (L i).T a

private theorem all_defect (a : F) :
    FiniteRank (allT L a ∘ₗ pp L cof - pp L cof ∘ₗ LinearMap.mulLeft k a) := by
  have h : {i | a ∉ Set.range (L i).j}.Finite := cof a
  rw [blocks L h.toFinset
    (allT L a ∘ₗ pp L cof - pp L cof ∘ₗ LinearMap.mulLeft k a)
    (fun i => (L i).T a ∘ₗ (L i).q - (L i).q ∘ₗ LinearMap.mulLeft k a)
    (fun _ _ => rfl)]
  · exact FiniteRank.sum _ _ fun i => ((L i).defect_q a).post _
  · intro i hi
    obtain ⟨s, rfl⟩ : a ∈ Set.range (L i).j := by simpa using hi
    rw [sub_eq_zero]; exact LinearMap.ext ((L i).T_q s)

private theorem sum_charge (a b : F) (s : Finset I)
    (good : ∀ i ∉ s, a ∈ Set.range (L i).j ∧ b ∈ Set.range (L i).j) :
    charge (allT L a) (allT L b) =
      ∑ i ∈ s, (L i).res (a • KaehlerDifferential.D k F b) := by
  let d i := (L i).T b ∘ₗ (L i).T a - (L i).T a ∘ₗ (L i).T b
  have fd i : FiniteRank (d i) := by
    have := ((L i).defect a b).sub ((L i).defect b a)
    rw [mul_comm a b, sub_sub_sub_cancel_left] at this; exact this
  rw [charge, ← map_sub,
    blocks L s (allT L b ∘ₗ allT L a - allT L a ∘ₗ allT L b)
      (fun i => d i ∘ₗ proj L i) (fun _ _ => rfl), map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Local.res_apply, charge, ← map_sub,
      ← tr_cyclic ((fd i).pre (proj L i)), LinearMap.comp_assoc]
    have : proj L i ∘ₗ inPart L i = LinearMap.id :=
      LinearMap.ext fun x => DFinsupp.single_eq_same (β := fun i => (L i).Q) (i := i)
    rw [this, LinearMap.comp_id]
  · intro i hi
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := good i hi
    simp only [d, Local.T_mul, mul_comm, sub_self, LinearMap.zero_comp]

variable [FiniteDimensional k (LinearMap.ker (pp L cof))]
  [FiniteDimensional k (Parts L ⧸ LinearMap.range (pp L cof))]

include cof

private theorem sum_res_basic (a b : F) :
    ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, (L i).res (a • KaehlerDifferential.D k F b) = 0 := by
  have h : {i | ¬(a ∈ Set.range (L i).j ∧ b ∈ Set.range (L i).j)}.Finite :=
    (cof a).and (cof b)
  filter_upwards [eventually_ge_atTop h.toFinset] with s hs
  rw [← sum_charge]
  · exact charge_zero _ _ _ _ (pp L cof) (all_defect L cof a) (all_defect L cof b)
      (LinearMap.ext fun x => mul_left_comm a b x)
  · exact fun i hi => by_contradiction fun hn => hi (hs (h.mem_toFinset.mpr hn))

theorem residue_theorem (ω : Ω[F⁄k]) :
    ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, (L i).res ω = 0 := by
  suffices ∀ a : F, ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, (L i).res (a • ω) = 0 by
    simpa using this 1
  have hw : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨b, rfl⟩ := h
    exact fun a => sum_res_basic L cof a b
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    filter_upwards [hx a, hy a] with s hp hq
    simp only [smul_add, map_add, Finset.sum_add_distrib, hp, hq, add_zero]
  | smul b x _ h =>
    intro a
    simpa only [← mul_smul] using h (a*b)

end Family

end OAI.NumberTheory.Vojta.Geometry.NumericalDimension
