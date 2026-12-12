module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests: basic API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

namespace Test

open Filter Module
open scoped Matrix Topology

variable {G : Type} [Group G] [TopologicalSpace G]

section

variable {R S : Type} [CommRing R] [CommRing S]
  (t : Test R G) {π σ : Rep R G}

/-! ### Morphisms of the tested representation. -/

/-- Postcomposition. -/
def homMap (f : π.Hom' σ) : t.Hom π →ₗ[R] t.Hom σ :=
  Representation.IntertwiningMap.llcomp _ _ _
    ⟨f.toLinearMap, fun g => f.isIntertwining' g.val⟩

@[simp] theorem homMap_apply_apply (f : π.Hom' σ) (a : t.Hom π) (v) :
    t.homMap f a v = f (a v) := rfl

def homEquiv (e : π.Equiv' σ) : t.Hom π ≃ₗ[R] t.Hom σ :=
  LinearEquiv.ofLinearMap
    (t.homMap e.toIntertwiningMap)
    (t.homMap e.symm.toIntertwiningMap)
    (by ext; exact Representation.Equiv.apply_symm_apply e _)
    (by ext; exact Representation.Equiv.symm_apply_apply e _)

@[simp] theorem homEquiv_apply_apply (e : π.Equiv' σ) (a : t.Hom π) (v) :
    t.homEquiv e a v = e (a v) := rfl

theorem mult_congr (e : π.IsEquiv σ) : t.mult π = t.mult σ :=
  (t.homEquiv e.some).finrank_eq

theorem homMap_eigen (f : π.Hom' σ) {s : Set (G × R)} {a : t.Hom π}
    (h : a ∈ t.Eigen π s) :
    t.homMap f a ∈ t.Eigen σ s := by
  intro z hz v
  rw [homMap_apply_apply, ← f.isIntertwining, h z hz, map_smul]

def eigenEquiv (e : π.Equiv' σ) (s : Set (G × R)) :
    t.Eigen π s ≃ₗ[R] t.Eigen σ s :=
  (t.homEquiv e).submoduleMap (p := t.Eigen π s) |>.trans
    (LinearEquiv.ofEq _ _ (by
      apply le_antisymm
      · rintro _ ⟨a, ha, rfl⟩
        exact t.homMap_eigen e.toIntertwiningMap ha
      · intro b hb
        exact ⟨_, t.homMap_eigen e.symm.toIntertwiningMap hb,
          (t.homEquiv e).apply_symm_apply _⟩))

/-! ### Matrix formulas and columns -/

def column (a : t.Hom π) (i : t.IX) : π :=
  a (Pi.single i 1)

theorem eval_eq_sum (a : t.Hom π) (v : t.IX → R) :
    a v = ∑ i, v i • t.column a i := by
  unfold column
  simp_rw [← map_smul, ← map_sum]
  congr 1
  ext
  simp [Finset.sum_apply, Pi.single_apply]

def columnLinear (π : Rep R G) (i : t.IX) : t.Hom π →ₗ[R] π where
  toFun a := t.column a i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem columnLinear_apply (a : t.Hom π) (i) :
    t.columnLinear π i a = t.column a i := rfl

theorem column_ext {a b : t.Hom π} (h : ∀ i, t.column a i = t.column b i) : a = b := by
  ext i; exact h i

theorem ρ_column (a : t.Hom π) (g : t.H) (i : t.IX) :
    π.ρ g (t.column a i) = ∑ j, t.ρ g j i • t.column a j := by
  change (π.res' t.H).ρ g (a _) = _
  rw [← a.isIntertwining, t.eval_eq_sum, t.rep_ρ_apply]
  simp

/-- A tuple defines an equivariant map. -/
def AreColumns (π : Rep R G) (x : t.IX → π) : Prop :=
  ∀ (g : t.H) i, π.ρ g (x i) = ∑ j, t.ρ g j i • x j

def lin (π : Rep R G) (x : t.IX → π) : t.rep →ₗ[R] π :=
  ∑ i, (LinearMap.proj i).smulRight (x i)

lemma lin_eval (x : t.IX → π) (v) : t.lin π x v = ∑ i, (v i) • x i := by
  simp [lin]

lemma lin_single (x : t.IX → π) (i) : t.lin π x (Pi.single i 1) = x i := by
  rw [lin_eval]
  simp [Pi.single_apply]

lemma lin_intertwines (x : t.IX → π) (g : t.H)
    (h : ∀ i, π.ρ g (x i) = ∑ j, t.ρ g j i • x j) :
    t.lin π x ∘ₗ t.rep.ρ g = π.ρ g ∘ₗ t.lin π x := by
  ext i
  change t.lin π x (t.rep.ρ g (Pi.single i 1)) = π.ρ g (t.lin π x (Pi.single i 1))
  rw [t.lin_single, t.lin_eval, h, rep_ρ_apply]
  simp

def fromColumns {x : t.IX → π} (h : t.AreColumns π x) : t.Hom π :=
  ⟨t.lin π x, fun g => t.lin_intertwines x g (h g)⟩

@[simp] theorem column_fromColumns {x : t.IX → π} (h : t.AreColumns π x) (i) :
    t.column (t.fromColumns h) i = x i := t.lin_single x i

theorem areColumns_iff (x : t.IX → π) :
    t.AreColumns π x ↔ ∃ a : t.Hom π, t.column a = x := by
  constructor
  · exact fun h => ⟨t.fromColumns h, funext (t.column_fromColumns h)⟩
  · rintro ⟨a,rfl⟩; exact t.ρ_column a

theorem mem_Eigen_iff (a : t.Hom π) (s : Set (G × R)) :
    a ∈ t.Eigen π s ↔ ∀ z ∈ s, ∀ i, π.ρ z.1 (t.column a i) = z.2 • t.column a i := by
  refine ⟨fun h z hz i => h z hz _, ?_⟩
  intro h z hz v
  rw [eval_eq_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h z hz, smul_comm]

@[simp] theorem eigen_empty (π : Rep R G) : t.Eigen π ∅ = ⊤ := by
  ext; simp [mem_Eigen_iff]

/-! ### Kernel and finite multiplicity -/

/-- Kernel, as a subgroup of G. -/
def ker : Subgroup G := t.ρ.ker.map t.H.subtype

theorem mem_ker {x : G} :
    x ∈ t.ker ↔ ∃ h : x ∈ t.H, t.ρ ⟨x,h⟩ = 1 := by
  constructor
  · rintro ⟨⟨x,h⟩,e,rfl⟩; exact ⟨h,e⟩
  · rintro ⟨h,e⟩; exact ⟨⟨_,h⟩,e,rfl⟩

theorem ker_le : t.ker ≤ t.H := by
  rintro _ ⟨x,_,rfl⟩; exact x.2

lemma ker_open : IsOpen (t.ker : Set G) :=
  t.co.isOpen.isOpenMap_subtype_val _ (t.lc.isOpen_fiber _)

lemma ker_co [IsTopologicalGroup G] : t.ker.IsCO :=
  t.co.of_le t.ker_open t.ker_le

lemma hom_mem_fixed (a : t.Hom π) (v) : a v ∈ π.Fixed t.ker := by
  rw [π.mem_Fixed]
  rintro _ ⟨g,hg,rfl⟩
  change t.ρ g = 1 at hg
  change (π.res' t.H).ρ g (a v) = _
  rw [← a.isIntertwining, t.rep_ρ_apply, hg, Matrix.one_mulVec]

def toColumns (π : Rep R G) : t.Hom π →ₗ[R] (t.IX → π.Fixed t.ker) :=
  LinearMap.pi fun i => (t.columnLinear π i).codRestrict _ (fun a => t.hom_mem_fixed a _)

lemma toColumns_injective : Function.Injective (t.toColumns π) := by
  intro a b hab
  exact t.column_ext fun i => congrArg Subtype.val (congrFun hab i)

lemma finiteHom [IsNoetherianRing R] (hadm : π.IsAdm) :
    Module.Finite R (t.Hom π) := by
  have := hadm.finite _ t.ker_open
  exact .of_injective _ t.toColumns_injective

end

section
variable {R : Type} [Field R] (t : Test R G) {π : Rep R G}

lemma mult_le (hadm : π.IsAdm) :
    t.mult π ≤ t.n * finrank R (π.Fixed t.ker) := by
  have := hadm.finite _ t.ker_open
  simpa [finrank_pi_fintype, IX, mult] using
    (t.toColumns π).finrank_le_finrank_of_injective t.toColumns_injective

lemma mult_pos (hadm : π.IsAdm) :
    0 < t.mult π ↔ Nontrivial (t.Hom π) := by
  have := t.finiteHom hadm
  exact Module.finrank_pos_iff

lemma mult_pos_iff (hadm : π.IsAdm) :
    0 < t.mult π ↔ ∃ (a : t.Hom π), ∃ v, a v ≠ 0 := by
  rw [t.mult_pos hadm]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := exists_ne (0 : t.Hom π)
    exact ⟨a, by by_contra! e; exact ha (DFunLike.ext _ _ e)⟩
  · rintro ⟨a,v,h⟩
    exact ⟨a,0,by rintro rfl; exact h rfl⟩

end

section
variable {R : Type} [CommRing R] (t : Test R G)

def Columns (π : Rep R G) : Submodule R (t.IX → π) :=
  (LinearMap.pi (t.columnLinear π)).range

lemma mem_Columns {π : Rep R G} {x : t.IX → π} :
    x ∈ t.Columns π ↔ t.AreColumns π x := (t.areColumns_iff x).symm

def columnEquiv (π : Rep R G) : t.Hom π ≃ₗ[R] t.Columns π :=
  LinearEquiv.ofInjective _ (fun _ _ h => t.column_ext (congrFun h))

lemma columnEquiv_apply {π : Rep R G} (a : t.Hom π) :
    (t.columnEquiv π a).val = t.column a := rfl

end

end Test
end OAI.NumberTheory.Transcendence.Modularity

namespace Rep

variable {R G : Type*} [CommRing R] [Group G]
  (π : Rep R G) {H : Subgroup G}

def FixedChar (χ : H →* R) : Submodule R π where
  carrier := {v | ∀ h : H, π.ρ h v = χ h • v}
  zero_mem' h := by simp
  add_mem' ha hb h := by rw [map_add, ha, hb, smul_add]
  smul_mem' r v hv h := by rw [map_smul, hv, smul_comm]

lemma mem_FixedChar (χ : H →* R) (v) :
    v ∈ π.FixedChar χ ↔ ∀ h : H, π.ρ h v = χ h • v := Iff.rfl

@[simp] lemma fixedChar_one :
    π.FixedChar (1 : H →* R) = π.Fixed H := by
  ext v; simp [mem_FixedChar, mem_Fixed, Subtype.forall]

end Rep

namespace OAI.NumberTheory.Transcendence.Modularity.Test

open Module
open scoped Matrix

/-! ### Character tests -/

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {H : Subgroup G}
  (co : H.IsCO) (χ : H →* R) (lc : IsLocallyConstant χ)

lemma ofChar_entry (g : H) (i j : Fin 1) :
    (ofChar co χ lc).ρ g i j = χ g := by
  change Matrix.scalar (Fin 1) (χ g) i j = _
  rw [Subsingleton.elim i j]; simp

lemma ofChar_rep (g : H) (v : Fin 1 → R) :
    (ofChar co χ lc).rep.ρ g v = χ g • v := by
  rw [rep_ρ_apply]
  funext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i, ofChar_entry]
  · rfl
  · exact fun j hj => (hj (Subsingleton.elim ..)).elim

lemma ofChar_areColumns (π : Rep R G) (x : Fin 1 → π) :
    (ofChar co χ lc).AreColumns π x ↔ x 0 ∈ π.FixedChar χ := by
  change (∀ (g : H) (i : Fin 1), π.ρ g (x i) = ∑ j : Fin 1, _ ) ↔ _
  simp [Fin.forall_fin_one, π.mem_FixedChar]

def ofCharHom (π : Rep R G) : (ofChar co χ lc).Hom π ≃ₗ[R] π.FixedChar χ :=
  LinearEquiv.ofBijective
    (((ofChar co χ lc).columnLinear π (0 : Fin 1)).codRestrict _
      (fun f => (ofChar_areColumns ..).mp ((ofChar co χ lc).ρ_column f)))
    (by
      constructor
      · intro f g h
        refine (ofChar co χ lc).column_ext ?_
        intro (i : Fin 1)
        rw [Subsingleton.elim i 0]
        exact congrArg Subtype.val h
      · rintro ⟨v,hv⟩
        let x (_ : Fin 1) := v
        have h := (ofChar_areColumns co χ lc π x).mpr hv
        exact ⟨(ofChar co χ lc).fromColumns h,
          Subtype.ext ((ofChar co χ lc).column_fromColumns h (0 : Fin 1))⟩)

lemma ofCharHom_apply (π : Rep R G) (f : (ofChar co χ lc).Hom π) :
    (ofCharHom co χ lc π f).val = (ofChar co χ lc).column f (0 : Fin 1) := rfl

lemma mult_ofChar (π : Rep R G) :
    (ofChar co χ lc).mult π = finrank R (π.FixedChar χ) :=
  (ofCharHom co χ lc π).finrank_eq

def trivHom (π : Rep R G) : (triv R co).Hom π ≃ₗ[R] π.Fixed H :=
  (ofCharHom _ _ _ π).trans (LinearEquiv.ofEq _ _ π.fixedChar_one)

lemma trivHom_apply (π : Rep R G) (f : (triv R co).Hom π) :
    (trivHom co π f).val = (triv R co).column f (0 : Fin 1) := rfl

lemma mult_triv (π : Rep R G) :
    (triv R co).mult π = finrank R (π.Fixed H) := (trivHom co π).finrank_eq

lemma triv_ρ (g : H) : (triv R co).ρ g = 1 := by
  change Matrix.scalar (Fin 1) (1 : R) = 1
  exact map_one _

lemma triv_ker : (triv R co).ker = H :=
  le_antisymm (triv R co).ker_le
    (fun _ hx => ((triv R co).mem_ker).mpr ⟨hx,triv_ρ _ _⟩)

/-! ### Changing rings -/

variable {S T : Type} [CommRing S] [CommRing T]

lemma ext {t u : Test R G} (hH : t.H = u.H) (hn : t.n = u.n)
    (hr : ∀ g h i j, t.ρ ⟨g,h⟩ i j =
      u.ρ ⟨g,hH ▸ h⟩ (Fin.cast hn i) (Fin.cast hn j)) :
    t = u := by
  rcases t with ⟨H,c,n,r,l⟩
  rcases u with ⟨H',c',n',r',l'⟩
  change H = H' at hH; change n = n' at hn
  subst H' n'
  congr
  exact DFunLike.ext _ _ fun g : H => Matrix.ext (hr g g.2)

lemma map_ρ (t : Test R G) (f : R →+* S) (g : t.H) :
    (t.map f).ρ g = (t.ρ g).map f := rfl

lemma map_entry (t : Test R G) (f : R →+* S) (g : t.H) (i j) :
    (t.map f).ρ g i j = f (t.ρ g i j) := rfl

@[simp] lemma map_id (t : Test R G) :
    t.map (.id R) = t := by
  exact ext rfl rfl (by intros; rfl)

lemma map_map (t : Test R G) (f : R →+* S) (g : S →+* T) :
    (t.map f).map g = t.map (g.comp f) := by
  exact ext rfl rfl (by intros; rfl)

lemma map_triv (f : R →+* S) :
    (triv R co).map f = triv S co := by
  refine ext rfl rfl ?_
  intro g h i j
  rw [map_ρ, triv_ρ, triv_ρ]
  rw [Matrix.map_one f f.map_zero f.map_one]
  rfl

lemma map_ofChar (f : R →+* S) :
    (ofChar co χ lc).map f =
      ofChar co (f.toMonoidHom.comp χ) (lc.comp f) := by
  refine ext rfl rfl ?_
  intro g h i j
  rw [map_entry, ofChar_entry, ofChar_entry]; rfl

lemma ker_le_map_ker (t : Test R G) (f : R →+* S) :
    t.ker ≤ (t.map f).ker := by
  intro g hg
  obtain ⟨h,r⟩ := t.mem_ker.mp hg
  exact (mem_ker _).mpr ⟨h, by rw [map_ρ, r, Matrix.map_one f f.map_zero f.map_one]⟩

lemma map_ker (t : Test R G) {f : R →+* S} (hf : Function.Injective f) :
    (t.map f).ker = t.ker := by
  refine le_antisymm ?_ (t.ker_le_map_ker f)
  intro g hg
  obtain ⟨h,r⟩ := (t.map f).mem_ker.mp hg
  refine t.mem_ker.mpr ⟨h, ?_⟩
  apply Matrix.map_injective hf
  beta_reduce
  rw [Matrix.map_one f f.map_zero f.map_one]
  exact r

/-! ### Isomorphism of tests -/

/-- Isomorphism including equality of testing subgroup. -/
structure Iso (t u : Test R G) where
  h : t.H = u.H
  e : t.rep ≃ₗ[R] u.rep
  equiv (g : G) (ht : g ∈ t.H) (hu : g ∈ u.H) (v) :
    e (t.rep.ρ ⟨g,ht⟩ v) = u.rep.ρ ⟨g,hu⟩ (e v)

def IsIso (t u : Test R G) : Prop := Nonempty (Iso t u)

namespace Iso

variable {t u z : Test R G}

def refl (t : Test R G) : Iso t t where
  h := rfl
  e := .refl ..
  equiv _ _ _ _ := rfl

def symm (d : Iso t u) : Iso u t where
  h := d.h.symm
  e := d.e.symm
  equiv g hu ht v := by
    apply d.e.injective
    rw [d.equiv g ht hu, d.e.apply_symm_apply, d.e.apply_symm_apply]

def trans (d : Iso t u) (f : Iso u z) : Iso t z where
  h := d.h.trans f.h
  e := d.e.trans f.e
  equiv g ht hz v := by
    simp only [LinearEquiv.trans_apply]
    rw [d.equiv g ht (d.h ▸ ht), f.equiv g _ hz]

def pre {π : Rep R G} (d : Iso t u) (a : u.Hom π) : t.Hom π :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (a.toLinearMap ∘ₗ d.e.toLinearMap) (by
      rintro ⟨g,ht⟩ v
      change a (d.e _) = _
      rw [d.equiv g ht (d.h ▸ ht), a.isIntertwining]
      rfl)

def homEquiv (d : Iso t u) (π : Rep R G) : t.Hom π ≃ₗ[R] u.Hom π where
  toFun := d.symm.pre
  invFun := d.pre
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv a := DFunLike.ext _ _ fun _ => congrArg a (d.e.symm_apply_apply _)
  right_inv a := DFunLike.ext _ _ fun _ => congrArg a (d.e.apply_symm_apply _)

def eigenEquiv (d : Iso t u) (π : Rep R G) (s : Set (G × R)) :
    t.Eigen π s ≃ₗ[R] u.Eigen π s :=
  (d.homEquiv π).submoduleMap _ |>.trans (LinearEquiv.ofEq _ _ (by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩ z hz v; exact ha z hz (d.e.symm v)
    · intro b hb
      exact ⟨_, fun z hz v => hb z hz (d.e v), (d.homEquiv π).apply_symm_apply _⟩))

end Iso

namespace IsIso

variable {t u z : Test R G}

@[refl] theorem refl (t : Test R G) : t.IsIso t := ⟨.refl _⟩

@[symm] theorem symm (d : t.IsIso u) : u.IsIso t := ⟨d.some.symm⟩

@[trans] theorem trans (d : t.IsIso u) (f : u.IsIso z) : t.IsIso z :=
  ⟨d.some.trans f.some⟩

theorem h (d : t.IsIso u) : t.H = u.H := d.some.h

theorem mult (d : t.IsIso u) (π : Rep R G) : t.mult π = u.mult π :=
  (d.some.homEquiv π).finrank_eq

theorem eigen (d : t.IsIso u) (π : Rep R G) (s : Set (G × R)) :
    finrank R (t.Eigen π s) = finrank R (u.Eigen π s) :=
  (d.some.eigenEquiv π s).finrank_eq

lemma scalar (d : t.IsIso u) {g : G} {ht : g ∈ t.H} {hu : g ∈ u.H} {x : R}
    (h : t.ρ ⟨g,ht⟩ = x • (1 : Matrix t.IX t.IX R)) :
    u.ρ ⟨g,hu⟩ = x • (1 : Matrix u.IX u.IX R) := by
  obtain ⟨d⟩ := d
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  obtain ⟨w,rfl⟩ := d.e.surjective v
  change u.rep.ρ _ (d.e w) = _
  rw [← d.equiv g ht hu, rep_ρ_apply, h]
  simp [Matrix.smul_mulVec]

lemma ker_le (d : t.IsIso u) : t.ker ≤ u.ker := by
  intro g hg
  obtain ⟨ht,h⟩ := t.mem_ker.mp hg
  have hu : g ∈ u.H := d.h ▸ ht
  rw [← one_smul R (1 : Matrix t.IX t.IX R)] at h
  exact u.mem_ker.mpr ⟨hu, (d.scalar h).trans (one_smul ..)⟩

theorem ker (d : t.IsIso u) : t.ker = u.ker := le_antisymm d.ker_le d.symm.ker_le

end IsIso
end OAI.NumberTheory.Transcendence.Modularity.Test
