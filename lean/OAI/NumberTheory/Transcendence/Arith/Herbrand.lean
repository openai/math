module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# An elementary Herbrand quotient calculation

For abelian groups with a finite cyclic action we study the index of the
norm image in the invariants. For the applications here, H¹ vanishes,
and we show directly the invariance of this index when enlarging by
finite index. We also calculate the index on permutation modules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Function Subgroup

variable {A B G : Type*} [CommGroup A] [CommGroup B] [Group G]

/-- Action on a multiplicative abelian group. -/
abbrev MAction (G A : Type*) [Group G] [CommGroup A] :=
  G →* Monoid.End A

namespace MAction

variable (ρ : MAction G A)

/-- The invariant subgroup. -/
def fixed : Subgroup A where
  carrier := {x | ∀ g, ρ g x = x}
  one_mem' _ := map_one _
  mul_mem' hx hy g := by rw [map_mul, hx, hy]
  inv_mem' hx g := by rw [map_inv, hx]

lemma mem_fixed (x : A) : x ∈ ρ.fixed ↔ ∀ g, ρ g x = x := Iff.rfl

/-- Difference operator. -/
def D (g : G) : A →* A :=
  MonoidHom.id A / (show A →* A from ρ g)

lemma D_apply (g : G) (x : A) : ρ.D g x = x / ρ g x := rfl

variable [Fintype G]

/-- Norm endomorphism. -/
def N : A →* A where
  toFun x := ∏ g, ρ g x
  map_one' := by simp
  map_mul' := by simp [Finset.prod_mul_distrib]

lemma N_apply (x : A) : ρ.N x = ∏ g, ρ g x := rfl

/-- Index of norms in invariants (zero for infinite index). -/
def h0 : ℕ := ρ.N.range.relIndex ρ.fixed

/-- Vanishing of H¹ (generator g). -/
def H90 (g : G) : Prop := ρ.N.ker ≤ (ρ.D g).range

lemma range_N : ρ.N.range ≤ ρ.fixed := by
  rintro _ ⟨x, rfl⟩ g
  rw [N_apply, map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun h ↦ by simp)

lemma range_D (g : G) : (ρ.D g).range ≤ ρ.N.ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, D_apply, map_div, div_eq_one, N_apply, N_apply]
  exact (Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun h ↦ by simp)).symm

lemma ker_N_eq {g : G} (h90 : ρ.H90 g) : ρ.N.ker = (ρ.D g).range :=
  le_antisymm h90 (range_D ρ g)
lemma ker_D {g : G} (hg : ∀ a, a ∈ zpowers g) : (ρ.D g).ker = ρ.fixed := by
  ext x
  rw [mem_fixed, MonoidHom.mem_ker, D_apply, div_eq_one]
  refine ⟨fun e a ↦ ?_, fun h ↦ (h g).symm⟩
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change ρ (g ^ n) x = x
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, ← e] using ih

lemma h0_eq (i : B →* A) (hi : Injective i) (hf : i.range = ρ.fixed)
    (f : A →* B) (he : ∀ x, ρ.N x = i (f x)) :
    ρ.h0 = f.range.index := by
  rw [h0, ← hf, ← index_comap]
  congr 1
  ext x
  simp [he, hi.eq_iff]

private lemma cat (i : A →* B) (hi : Injective i)
    (D : A →* A) (E : B →* B) (h : ∀ x, E (i x) = i (D x)) :
    (D.ker.map i).relIndex E.ker * (D.range.map i).relIndex E.range = i.range.index := by
  have h₁ : D.ker.map i = i.range ⊓ E.ker := by
    ext x
    simp only [mem_map, mem_inf, MonoidHom.mem_range, MonoidHom.mem_ker]
    rw [← exists_and_right]
    exact exists_congr (fun a ↦ by
      by_cases e : i a = x
      · simp [← e, h, map_eq_one_iff i hi]
      · simp [e])
  have h₂ : D.range.map i = i.range.map E := by
    ext
    simp [h]
  rw [h₁, inf_relIndex_right, h₂, ← index_comap, comap_map_eq,
    ← relIndex_sup_left]
  exact relIndex_mul_index le_sup_left

variable (σ : MAction G B)

/-- Finite-index invariance of the Herbrand quotient in the H¹-acyclic case. -/
lemma transfer {g : G} (hg : ∀ a, a ∈ zpowers g)
    (ha : ρ.H90 g) (hb : σ.H90 g)
    (i : A →* B) (hi : Injective i) (hf : i.range.index ≠ 0)
    (he : ∀ a x, σ a (i x) = i (ρ a x)) :
    ρ.h0 = σ.h0 := by
  have e (x) : σ.N (i x) = i (ρ.N x) := by simp [N_apply, he]
  have h₁ := cat i hi (ρ.D g) (σ.D g) (by simp [D_apply, he])
  rw [ker_D ρ hg, ker_D σ hg, mul_comm] at h₁
  have h₂ := cat i hi _ _ e
  rw [ker_N_eq ρ ha, ker_N_eq σ hb] at h₂
  rw [← h₁, mul_ne_zero_iff] at hf
  have k := mul_left_cancel₀ hf.1 (h₁.trans h₂.symm)
  have hf' : ρ.fixed.map i ≤ σ.fixed := by
    rintro _ ⟨x,hx,rfl⟩ a
    rw [he, hx]
  have hn : ρ.N.range.map i ≤ σ.N.range := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, e x⟩
  apply mul_right_cancel₀ hf.2
  rw [h0, h0, ← relIndex_map_map_of_injective _ _ hi,
    relIndex_mul_relIndex _ _ _ (map_mono ρ.range_N) hf', k, mul_comm,
    relIndex_mul_relIndex _ _ _ hn σ.range_N]

/-- Product action. -/
def prod : MAction G (A × B) where
  toFun g := MonoidHom.prodMap (ρ g) (σ g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' _ _ := by rw [map_mul, map_mul]; rfl

lemma N_prod (x : A × B) :
    (prod ρ σ).N x = (ρ.N x.1, σ.N x.2) := by
  rw [N_apply]
  apply Prod.ext
  · exact map_prod (MonoidHom.fst A B) _ _
  · exact map_prod (MonoidHom.snd A B) _ _

lemma H90_prod {g : G} (h : ρ.H90 g) (k : σ.H90 g) :
    (prod ρ σ).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_prod, Prod.ext_iff] at hx
  obtain ⟨a,ha⟩ := h hx.1
  obtain ⟨b,hb⟩ := k hx.2
  exact ⟨(a,b),Prod.ext ha hb⟩

lemma h0_prod : (prod ρ σ).h0 = ρ.h0 * σ.h0 := by
  let i := ρ.fixed.subtype.prodMap σ.fixed.subtype
  have hf : (prod ρ σ).fixed = i.range := by
    ext ⟨a,b⟩
    simp [prod, mem_fixed, i, mem_prod]
    rw [← forall_and]
    exact forall_congr' (fun _ ↦ Prod.ext_iff)
  rw [h0, hf, ← index_comap, h0, h0, relIndex, relIndex, ← index_prod]
  congr 1
  ext ⟨a,b⟩
  simp [i, N_prod]
  rfl

lemma index_pow_Z (n : ℕ) :
    (powMonoidHom (α := Multiplicative ℤ) n).range.index = n := by
  have e : (powMonoidHom (α := Multiplicative ℤ) n).range =
      (AddSubgroup.zmultiples (n : ℤ)).toSubgroup := by
    ext x
    change (∃ y : ℤ, n • y = x.toAdd) ↔ (∃ y : ℤ, y • (n : ℤ) = x.toAdd)
    simp [mul_comm]
  rw [e, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]

/-- The trivial ℤ module. -/
def Z (G : Type*) [Group G] : MAction G (Multiplicative ℤ) :=
  1

lemma N_Z (x) : (Z G).N x = x ^ Fintype.card G := by
  rw [N_apply]
  change ∏ _g : G, x = _
  simp

lemma H90_Z (g : G) : (Z G).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_Z] at hx
  have : x = 1 := pow_left_injective (Fintype.card_pos (α := G)).ne'
    (hx.trans (one_pow _).symm)
  rw [this]
  exact one_mem _

lemma h0_Z : (Z G).h0 = Fintype.card G := by
  have hf : (Z G).fixed = ⊤ := top_unique (fun _ _ _ ↦ rfl)
  have e : (Z G).N = powMonoidHom (Fintype.card G) := MonoidHom.ext N_Z
  rw [h0, hf, relIndex_top_right, e, index_pow_Z]

/-! ### Permutation modules -/

open scoped Classical

/-- Action by permuting factors. -/
def perm (G I A : Type*) [Group G] [MulAction G I] [CommGroup A] :
    MAction G (I → A) where
  toFun g :=
    { toFun := fun x i ↦ x (g⁻¹ • i)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext; simp; rfl
  map_mul' := by intros; ext; simp [mul_smul]; rfl

variable {I J : Type*} [MulAction G I]

omit [Fintype G] in
lemma perm_apply (g : G) (x : I → A) (i : I) :
    perm G I A g x i = x (g⁻¹ • i) := rfl

lemma div_mem_D {g : G} (hg : ∀ a, a ∈ zpowers g) (x : A) (a : G) :
    x / ρ a x ∈ (ρ.D g).range := by
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change x / ρ (g ^ n) x ∈ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, ← div_mul_div_cancel x (ρ (g ^ n) x)]
    exact mul_mem ih ⟨_,rfl⟩

private lemma sparse [Fintype I] {g : G} (hg : ∀ a, a ∈ zpowers g)
    (rep : I → Prop) (hr : ∀ i, ∃ a : G, rep (a • i)) (x : I → A) :
    ∃ y : I → A, (∀ i, ¬ rep i → y i = 1) ∧ x / y ∈ ((perm G I A).D g).range := by
  choose a ha using hr
  refine ⟨∏ i, perm G I A (a i) (Pi.mulSingle i (x i)), ?_, ?_⟩
  · intro j hj
    rw [Finset.prod_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [perm_apply, Pi.mulSingle_eq_of_ne]
    intro e
    exact hj (by rw [inv_smul_eq_iff.mp e]; exact ha i)
  · have e : x = ∏ i : I, (Pi.mulSingle i (x i) : I → A) := by
      ext j
      simp [Finset.prod_apply, Pi.mulSingle_apply]
    nth_rw 1 [e]
    rw [← Finset.prod_div_distrib]
    exact prod_mem (fun i _ ↦ div_mem_D _ hg _ _)

/-- For a permutation module on I, h0 is a product over orbits J. -/
lemma herbrand_perm (A : Type*) [CommGroup A] [Fintype I] [Fintype J]
    {g : G} (hg : ∀ a, a ∈ zpowers g)
    (b : I → J) (r : J → I) (hb : ∀ a : G, ∀ i, b (a • i) = b i)
    (hr : ∀ j, b (r j) = j)
    (ho : ∀ i, ∃ a : G, a • i = r (b i))
    (d : J → ℕ) (hd : ∀ j, d j = Nat.card (MulAction.stabilizer G (r j)))
    (hi : ∀ j, Injective (fun x : A ↦ x ^ d j)) :
    (perm G I A).H90 g ∧
    (perm G I A).h0 = ∏ j, (powMonoidHom (α := A) (d j)).range.index := by
  let t := perm G I A
  let f : (J → A) →* (I → A) := ⟨⟨fun x i ↦ x (b i), rfl⟩, fun _ _ ↦ rfl⟩
  have hfix {y} (hy : y ∈ t.fixed) (i) : y (r (b i)) = y i := by
    obtain ⟨a,ha⟩ := ho i
    simpa [t, perm_apply, ha] using congrFun (hy a⁻¹) i
  have hf : t.fixed = f.range := by
    apply le_antisymm
    · exact fun y hy ↦ ⟨fun j ↦ y (r j), funext (hfix hy)⟩
    · rintro _ ⟨x,rfl⟩ a
      ext i
      exact congrArg x (hb a⁻¹ i)
  have comp (y : I → A) (hy : ∀ i, r (b i) ≠ i → y i = 1) (j) :
      t.N y (r j) = y (r j) ^ d j := by
    let S := MulAction.stabilizer G (r j)
    rw [N_apply, Finset.prod_apply, hd]
    simp only [t, perm_apply]
    have e (a : G) : y (a⁻¹ • r j) = if a ∈ S then y (r j) else 1 := by
      split_ifs with h
      · rw [show a⁻¹ • r j = _ from S.inv_mem h]
      · apply hy
        rw [hb, hr]
        intro e
        exact h (inv_smul_eq_iff.mp e.symm).symm
    simp_rw [e]
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    exact (Fintype.card_subtype _).symm.trans (Nat.card_eq_fintype_card (α := S)).symm
  have rep (x : I → A) : ∃ y, x / y ∈ (t.D g).range ∧
      (∀ i, r (b i) ≠ i → y i = 1) ∧ ∀ j, t.N x (r j) = y (r j) ^ d j := by
    obtain ⟨y,hy,h⟩ := sparse hg (fun i ↦ r (b i) = i) (by
      intro i; obtain ⟨a,ha⟩ := ho i; exact ⟨a, by rw [hb, ha]⟩) x
    have e := range_D t g h
    rw [MonoidHom.mem_ker, map_div, div_eq_one] at e
    exact ⟨y,h,hy, e.symm ▸ comp y hy⟩
  constructor
  · intro x (hx : t.N x = 1)
    obtain ⟨y,h,hy,k⟩ := rep x
    have : y = 1 := by
      ext i
      by_cases e : r (b i) = i
      · specialize k (b i)
        rw [hx, e] at k
        exact hi (b i) (k.symm.trans (one_pow _).symm)
      exact hy i e
    rwa [this, div_one] at h
  · rw [h0, hf, ← index_comap, ← index_pi]
    congr 1
    ext x
    rw [mem_comap, mem_pi]
    constructor
    · rintro ⟨y,e⟩ j -
      obtain ⟨z,-,-,k⟩ := rep y
      specialize k j
      rw [e] at k
      change x (b (r j)) = _ at k
      rw [hr] at k
      exact ⟨_,k.symm⟩
    intro h
    choose z hz using fun j ↦ (show ∃ w, w ^ d j = x j from h j trivial)
    let y (i) := if r (b i) = i then z (b i) else 1
    refine ⟨y, funext (fun i ↦ ?_)⟩
    change t.N y i = x (b i)
    rw [← hfix (range_N t ⟨y,rfl⟩), comp y (fun i h ↦ ite_eq_right h)]
    simp [y, hr, hz]

lemma regular (G A : Type*) [Group G] [Fintype G] [CommGroup A]
    {g : G} (hg : ∀ a, a ∈ zpowers g) :
    (perm G G A).H90 g ∧ (perm G G A).h0 = 1 := by
  have hd : 1 = Nat.card (MulAction.stabilizer G (1 : G)) := by
    simp
  have hi : (powMonoidHom (α := A) 1).range = ⊤ :=
    top_unique (fun x _ ↦ ⟨x,pow_one x⟩)
  simpa [hi] using herbrand_perm A hg (fun _ : G ↦ ()) (fun _ ↦ 1)
    (by intros; rfl) (by intros; rfl) (fun i ↦ ⟨i⁻¹, inv_mul_cancel i⟩)
    (fun _ ↦ 1) (fun _ ↦ hd) (by simp [Injective])

end MAction

namespace MAction

/-! ### Field action -/

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- Galois action on the multiplicative group. -/
def field : MAction Gal(L/K) Lˣ where
  toFun g := Units.map g.toAlgHom.toMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl

variable [FiniteDimensional K L] [IsGalois K L]

lemma field_fixed :
    (field K L).fixed = (Units.map (algebraMap K L).toMonoidHom).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := (IsGalois.mem_bot_iff_fixed (F := K) x.val).mpr
      (fun g ↦ congrArg Units.val (hx g))
    have ne : a ≠ 0 := fun e ↦ x.ne_zero (by rw [← ha, e, map_zero])
    exact ⟨Units.mk0 _ ne, Units.ext ha⟩
  · rintro _ ⟨a,rfl⟩ g
    exact Units.ext (g.commutes _)

lemma field_N (x : Lˣ) :
    (field K L).N x = Units.map (algebraMap K L).toMonoidHom
      (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [N_apply]
  refine (map_prod (Units.coeHom L) _ _).trans ?_
  exact (Algebra.norm_eq_prod_automorphisms K x.val).symm

lemma field_h0 :
    (field K L).h0 = (Units.map (Algebra.norm K (S := L))).range.index :=
  h0_eq _ _ (Units.map_injective (algebraMap K L).injective)
    (field_fixed K L).symm _ (field_N K L)

lemma field_H90 [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ zpowers g) :
    (field K L).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, field_N,
    (map_eq_one_iff _ (Units.map_injective (algebraMap K L).injective))] at hx
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg
    (x := x.val) (congrArg Units.val hx)
  refine ⟨y,Units.ext ?_⟩
  rw [D_apply, Units.val_div_eq_div_val]
  exact hy

end MAction
end OAI.NumberTheory.Transcendence.Arith
