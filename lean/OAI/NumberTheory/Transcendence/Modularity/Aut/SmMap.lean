module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs

/-!
# Maps and direct sums of representations

Thin wrappers over Mathlib (`Representation.IntertwiningMap`, `Representation.Equiv`,
`Representation.directSum`) for `Rep` bundling; cf. `OAI.NumberTheory.Transcendence.Arith.Artin`
for analogous finite-dimensional API when the kernel is open.
For dot notation on `Hom'` and `Equiv'`, declare the types using `Hom'` and `Equiv'`
rather than unfolded types where possible. The apostrophe variants of
some Mathlib operations (e.g. `Equiv'.symm'`, `Hom'.comp'`) have these result types.
-/

@[expose] public section
noncomputable section

open Function

namespace Rep

variable {R G H : Type*} [CommRing R] [Group G] [Group H]
  {π : Rep R G} {σ : Rep R G} {τ : Rep R G} {υ : Rep R G}

/-- Construct an intertwiner. -/
def hom (π : Rep R G) (σ : Rep R G) (f : π →ₗ[R] σ)
    (hf : ∀ g x, f (π.ρ g x) = σ.ρ g (f x)) : π.Hom' σ :=
  ⟨f, fun g => LinearMap.ext (hf g)⟩

/-- Construct an equivalence. -/
def equiv (π : Rep R G) (σ : Rep R G) (f : π ≃ₗ[R] σ)
    (hf : ∀ g x, f (π.ρ g x) = σ.ρ g (f x)) : π.Equiv' σ :=
  .mk f fun g => LinearMap.ext (hf g)

@[simp] theorem hom_apply (f : π →ₗ[R] σ) (hf) (x : π) : π.hom σ f hf x = f x := rfl
@[simp] theorem equiv_apply (f : π ≃ₗ[R] σ) (hf) (x : π) : π.equiv σ f hf x = f x := rfl

namespace Hom'

variable (f : π.Hom' σ)

theorem map_ρ (g : G) (x : π) : f (π.ρ g x) = σ.ρ g (f x) :=
  f.isIntertwining _ _ g x

abbrev id' (π : Rep R G) : π.Hom' π := .id _
abbrev comp' (k : τ.Hom' π) : τ.Hom' σ := f.comp k
abbrev ofBijective' (hf : Bijective f) : π.Equiv' σ := f.ofBijective hf

theorem id'_apply (x : π) : id' π x = x := rfl
theorem comp'_apply (k : τ.Hom' π) (x : τ) : f.comp' k x = f (k x) := rfl
@[simp] theorem ofBijective'_apply (hf) (x : π) : f.ofBijective' hf x = f x := rfl

def pull (i : H →* G) : (π.pull i).Hom' (σ.pull i) :=
  hom _ _ f.toLinearMap fun g => f.map_ρ (i g)
abbrev res' (K : Subgroup G) : (π.res' K).Hom' (σ.res' K) :=
  f.pull K.subtype
def twist (χ : G →* R) : (π.twist χ).Hom' (σ.twist χ) :=
  hom _ _ f.toLinearMap fun g x => by
    change f (χ g • π.ρ g x) = χ g • σ.ρ g (f x)
    rw [map_smul, f.map_ρ]

theorem pull_apply (i : H →* G) (x : π.pull i) : f.pull i x = f x := rfl
theorem res'_apply (K : Subgroup G) (x : π.res' K) : f.res' K x = f x := rfl
theorem twist_apply (χ : G →* R) (x : π.twist χ) : f.twist χ x = f x := rfl

theorem mem_Fixed {K : Subgroup G} {x : π} (hx : x ∈ π.Fixed K) :
    f x ∈ σ.Fixed K :=
  σ.mem_Fixed.mpr fun g hg => by rw [← f.map_ρ, π.mem_Fixed.mp hx g hg]

def fixed (K : Subgroup G) : π.Fixed K →ₗ[R] σ.Fixed K :=
  f.toLinearMap.restrict (fun _ => f.mem_Fixed)

@[simp] theorem fixed_apply (K : Subgroup G) (x : π.Fixed K) :
    (f.fixed K x : σ) = f x := rfl

theorem injective_fixed (hf : Injective f) (K : Subgroup G) :
    Injective (f.fixed K) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

theorem mem_Fixed_iff (hf : Injective f) {K : Subgroup G} {x : π} :
    f x ∈ σ.Fixed K ↔ x ∈ π.Fixed K :=
  ⟨fun h => π.mem_Fixed.mpr fun g hg =>
      hf ((f.map_ρ g x).trans (σ.mem_Fixed.mp h g hg)),
    fun h => f.mem_Fixed h⟩

theorem eq_zero_iff : f = 0 ↔ ∀ x, f x = 0 :=
  ⟨by rintro rfl _; rfl, fun h => DFunLike.ext _ _ h⟩

theorem exists_ne_zero (h : f ≠ 0) : ∃ x, f x ≠ 0 :=
  not_forall.mp (mt f.eq_zero_iff.mpr h)

theorem ne_zero [Nontrivial π] (hf : Injective f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := _root_.exists_ne (0 : π)
  rintro rfl
  exact hx (hf rfl)

end Hom'

def pullHom (π : Rep R G) (σ : Rep R G) (i : H →* G) :
    π.Hom' σ →ₗ[R] (π.pull i).Hom' (σ.pull i) where
  toFun f := f.pull i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fixedHom (π : Rep R G) (σ : Rep R G) (K : Subgroup G) :
    π.Hom' σ →ₗ[R] (π.Fixed K →ₗ[R] σ.Fixed K) where
  toFun f := f.fixed K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pullHom_apply (i : H →* G) (f : π.Hom' σ) :
    π.pullHom σ i f = f.pull i := rfl
@[simp] theorem fixedHom_apply (K : Subgroup G) (f : π.Hom' σ) :
    π.fixedHom σ K f = f.fixed K := rfl

theorem pullHom_injective (π : Rep R G) (σ : Rep R G) (i : H →* G) :
    Injective (π.pullHom σ i) :=
  fun _ _ e => DFunLike.ext _ _ fun x => DFunLike.congr_fun e x

theorem pullHom_surjective (π : Rep R G) (σ : Rep R G) {i : H →* G} (hi : Surjective i) :
    Surjective (π.pullHom σ i) := fun f =>
  ⟨π.hom σ f.toLinearMap fun g => by obtain ⟨a, rfl⟩ := hi g; exact f.map_ρ a, rfl⟩

def Hom'.untwist {χ : G →* R} (f : (π.twist χ).Hom' (σ.twist χ)) : π.Hom' σ :=
  hom _ _ f.toLinearMap fun g x => by
    apply ((Group.isUnit g).map χ).smul_left_cancel.mp
    rw [← map_smul]
    exact f.map_ρ g x

def twistHom (π : Rep R G) (σ : Rep R G) (χ : G →* R) :
    π.Hom' σ ≃ₗ[R] (π.twist χ).Hom' (σ.twist χ) where
  toFun f := f.twist χ
  invFun := Hom'.untwist
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem twistHom_apply (χ : G →* R) (f : π.Hom' σ) :
    π.twistHom σ χ f = f.twist χ := rfl

abbrev compHom (π : Rep R G) (σ : Rep R G) (τ : Rep R G) :
    σ.Hom' τ →ₗ[R] π.Hom' σ →ₗ[R] π.Hom' τ :=
  Representation.IntertwiningMap.llcomp ..

@[simp] theorem compHom_apply (k : σ.Hom' τ) (f : π.Hom' σ) :
    π.compHom σ τ k f = k.comp' f := rfl

def linearizeHom (π : Rep R G) (σ : Rep R G) : π.Hom' σ →ₗ[R] π →ₗ[R] σ where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearizeHom_apply (f : π.Hom' σ) :
    π.linearizeHom σ f = f.toLinearMap := rfl

def evalHom (π : Rep R G) (σ : Rep R G) : π →ₗ[R] π.Hom' σ →ₗ[R] σ :=
  (π.linearizeHom σ).flip

@[simp] theorem evalHom_apply (x : π) (f : π.Hom' σ) :
    π.evalHom σ x f = f x := rfl

namespace Equiv'

variable (f : π.Equiv' σ)

abbrev hom' : π.Hom' σ := f.toIntertwiningMap
abbrev refl' (π : Rep R G) : π.Equiv' π := .refl _
abbrev symm' : σ.Equiv' π := f.symm
abbrev trans' (k : σ.Equiv' τ) : π.Equiv' τ := f.trans k

include f in
theorem isEquiv : π.IsEquiv σ := ⟨f⟩

theorem map_ρ (g : G) (x : π) : f (π.ρ g x) = σ.ρ g (f x) := f.hom'.map_ρ ..
theorem injective : Injective f := EquivLike.injective _
theorem surjective : Surjective f := EquivLike.surjective _
theorem bijective : Bijective f := EquivLike.bijective _

@[simp] theorem hom'_apply (x : π) : f.hom' x = f x := rfl
@[simp] theorem refl'_apply (x : π) : refl' π x = x := rfl
theorem trans'_apply (k : σ.Equiv' τ) (x : π) : f.trans' k x = k (f x) := rfl
theorem apply_symm'_apply (x : σ) : f (f.symm' x) = x := f.apply_symm_apply _
theorem symm'_apply_apply (x : π) : f.symm' (f x) = x := f.symm_apply_apply _

def pull (i : H →* G) : (π.pull i).Equiv' (σ.pull i) :=
  equiv _ _ f.toLinearEquiv fun g => f.map_ρ (i g)
abbrev res' (K : Subgroup G) : (π.res' K).Equiv' (σ.res' K) :=
  f.pull K.subtype
def twist (χ : G →* R) : (π.twist χ).Equiv' (σ.twist χ) :=
  equiv _ _ f.toLinearEquiv (f.hom'.twist χ).map_ρ

theorem pull_apply (i : H →* G) (x : π.pull i) : f.pull i x = f x := rfl
theorem res'_apply (K : Subgroup G) (x : π.res' K) : f.res' K x = f x := rfl
theorem twist_apply (χ : G →* R) (x : π.twist χ) : f.twist χ x = f x := rfl

def fixed (K : Subgroup G) : π.Fixed K ≃ₗ[R] σ.Fixed K :=
  .ofLinearMap (f.hom'.fixed K) (f.symm'.hom'.fixed K)
    (LinearMap.ext fun _ => Subtype.ext (f.apply_symm'_apply _))
    (LinearMap.ext fun _ => Subtype.ext (f.symm'_apply_apply _))

@[simp] theorem fixed_apply (K : Subgroup G) (x : π.Fixed K) :
    (f.fixed K x : σ) = f x := rfl

def postHom (τ : Rep R G) : τ.Hom' π ≃ₗ[R] τ.Hom' σ :=
  .ofLinearMap (compHom _ _ _ f.hom') (compHom _ _ _ f.symm'.hom')
    (LinearMap.ext fun _ => DFunLike.ext _ _ fun _ => f.apply_symm'_apply _)
    (LinearMap.ext fun _ => DFunLike.ext _ _ fun _ => f.symm'_apply_apply _)

@[simp] theorem postHom_apply (k : τ.Hom' π) : f.postHom τ k = f.hom'.comp' k := rfl

def preHom (τ : Rep R G) : σ.Hom' τ ≃ₗ[R] π.Hom' τ :=
  .ofLinearMap ((compHom _ _ _).flip f.hom') ((compHom _ _ _).flip f.symm'.hom')
    (LinearMap.ext fun k => DFunLike.ext _ _ fun _ => congrArg k (f.symm'_apply_apply _))
    (LinearMap.ext fun k => DFunLike.ext _ _ fun _ => congrArg k (f.apply_symm'_apply _))

@[simp] theorem preHom_apply (k : σ.Hom' τ) : f.preHom τ k = k.comp' f.hom' := rfl

end Equiv'

namespace IsEquiv
variable (e : π.IsEquiv σ)
include e
def equiv : π.Equiv' σ := e.some
omit e in
@[refl] theorem refl (π : Rep R G) : π.IsEquiv π := ⟨.refl _⟩
@[symm] theorem symm : σ.IsEquiv π := ⟨e.equiv.symm⟩
theorem trans (e' : σ.IsEquiv τ) : π.IsEquiv τ := ⟨e.equiv.trans e'.equiv⟩
theorem pull (i : H →* G) : (π.pull i).IsEquiv (σ.pull i) := ⟨e.equiv.pull i⟩
theorem res' (K : Subgroup G) : (π.res' K).IsEquiv (σ.res' K) := e.pull K.subtype
theorem twist (χ : G →* R) : (π.twist χ).IsEquiv (σ.twist χ) := ⟨e.equiv.twist χ⟩
end IsEquiv

theorem isEquiv_pull_iff {i : H →* G} (hi : Surjective i) :
    (π.pull i).IsEquiv (σ.pull i) ↔ π.IsEquiv σ :=
  ⟨fun ⟨e⟩ => ⟨π.equiv σ e.toLinearEquiv fun g => by
      obtain ⟨a, rfl⟩ := hi g
      exact e.map_ρ a⟩,
    fun h => h.pull i⟩

theorem isEquiv_twist_iff (χ : G →* R) :
    (π.twist χ).IsEquiv (σ.twist χ) ↔ π.IsEquiv σ :=
  ⟨fun ⟨e⟩ => ⟨π.equiv σ e.toLinearEquiv e.hom'.untwist.map_ρ⟩,
    fun h => h.twist χ⟩

theorem Fixed_pull (π : Rep R G) (i : H →* G) (K : Subgroup H) :
    (π.pull i).Fixed K = π.Fixed (K.map i) := by
  ext x
  rw [mem_Fixed, π.mem_Fixed]
  refine ⟨?_, fun h g hg => h _ ⟨g, hg, rfl⟩⟩
  rintro h _ ⟨g, hg, rfl⟩
  exact h g hg

theorem Fixed_twist (π : Rep R G) (χ : G →* R) {K : Subgroup G} (hχ : ∀ g ∈ K, χ g = 1) :
    (π.twist χ).Fixed K = π.Fixed K := by
  ext x
  rw [mem_Fixed, π.mem_Fixed]
  refine forall_congr' fun g => forall_congr' fun hg => ?_
  rw [twist_ρ, hχ g hg, one_smul]

/-! ## Direct sums -/

variable {ι : Type*} (P : ι → Rep R G)
open DirectSum

abbrev dsum : Rep R G := .of (.directSum (fun i => (P i).ρ))

theorem dsum_ρ (g : G) : (dsum P).ρ g = lmap fun i => (P i).ρ g := rfl
theorem dsum_ρ_apply (g : G) (x : dsum P) (i : ι) :
    (dsum P).ρ g x i = (P i).ρ g (x i) :=
  lmap_apply (fun j => (P j).ρ g) x i

def dsumProj (i : ι) : (dsum P).Hom' (P i) :=
  hom _ _ (component R ι (fun j => P j) i) fun g x => dsum_ρ_apply P g x i

theorem dsumProj_apply (i : ι) (x : dsum P) : dsumProj P i x = x i := rfl

section

variable [DecidableEq ι]

def dsumIn (i : ι) : (P i).Hom' (dsum P) :=
  hom _ _ (lof R ι (fun j => P j) i) fun g x =>
    (lmap_lof (fun j => (P j).ρ g) i x).symm

theorem dsumIn_apply (i : ι) (x : P i) :
    dsumIn P i x = lof R ι (fun j => P j) i x := rfl

@[simp] theorem dsumProj_In (i : ι) (x : P i) : dsumProj P i (dsumIn P i x) = x :=
  of_eq_same ..

theorem dsumIn_injective (i : ι) : Injective (dsumIn P i) :=
  LeftInverse.injective (dsumProj_In P i)

theorem dsumProj_In_of_ne {i j : ι} (h : i ≠ j) (x : P j) :
    dsumProj P i (dsumIn P j x) = 0 :=
  of_eq_of_ne _ _ _ h

theorem dsum_sum_support [∀ i (x : P i), Decidable (x ≠ 0)] (x : dsum P) :
    ∑ i ∈ DFinsupp.support x, dsumIn P i (dsumProj P i x) = x :=
  sum_support_of x

@[elab_as_elim] theorem dsum_induction {motive : dsum P → Prop} (x : dsum P)
    (zero : motive 0) (single : ∀ i (y : P i), motive (dsumIn P i y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  DirectSum.induction_on x zero single add

def dsumLift (f : ∀ i, (P i).Hom' π) : (dsum P).Hom' π :=
  hom _ _ (toModule R ι π fun i => (f i).toLinearMap) fun g x => by
    induction x using dsum_induction with
    | zero => simp
    | single i x =>
      rw [← (dsumIn P i).map_ρ, dsumIn_apply, dsumIn_apply, toModule_lof, toModule_lof]
      exact (f i).map_ρ ..
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

@[simp] theorem dsumLift_In (f : ∀ i, (P i).Hom' π) (i : ι) (x : P i) :
    dsumLift P f (dsumIn P i x) = f i x :=
  toModule_lof R (φ := fun j => (f j).toLinearMap) i x

end

theorem dsum_ext {x y : dsum P} (h : ∀ i, dsumProj P i x = dsumProj P i y) : x = y :=
  DFinsupp.ext h

theorem dsumProj_surjective (i : ι) : Surjective (dsumProj P i) := by
  classical
  exact fun x => ⟨_, dsumProj_In P i x⟩

variable (Q : ι → Rep R G)

def dsumMap (f : ∀ i, (P i).Hom' (Q i)) : (dsum P).Hom' (dsum Q) :=
  hom _ _ (lmap fun i => (f i).toLinearMap) fun g x => by
    apply DFinsupp.ext
    intro i
    rw [lmap_apply, dsum_ρ_apply, dsum_ρ_apply, lmap_apply]
    exact (f i).map_ρ ..

section
variable (f : ∀ i, (P i).Hom' (Q i))

theorem dsumMap_apply (x : dsum P) (i : ι) : dsumMap P Q f x i = f i (x i) :=
  lmap_apply (fun j => (f j).toLinearMap) x i

@[simp] theorem dsumProj_Map (x : dsum P) (i : ι) :
    dsumProj Q i (dsumMap P Q f x) = f i (dsumProj P i x) :=
  dsumMap_apply ..

@[simp] theorem dsumMap_In [DecidableEq ι] (i : ι) (x : P i) :
    dsumMap P Q f (dsumIn P i x) = dsumIn Q i (f i x) :=
  lmap_lof (fun j => (f j).toLinearMap) i x

end

end Rep
