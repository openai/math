module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import OAI.NumberTheory.Transcendence.Shared.DenseNF

/-!
# Span of the Galois orbit

Irreducibility gives an ultrafilter on automorphisms fixing the algebraic numbers such that the
images of each finite tuple on any member set span its orbit. Algebraic tuples generate this
span.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

@[expose] public section

def Fix (g : Arch) : Prop := ∀ z ∈ alpha, g z = z

abbrev Auto := {g : Arch // Fix g}

def orbit (x : X → ℂ) : Set (X → ℂ) :=
  Set.range (fun g : Auto => g.val ∘ x)

def hull (x : X → ℂ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ (orbit x)

end

open Groups
variable [Finite X]

omit [Finite X] in
lemma self_orbit (x : X → ℂ) : x ∈ orbit x :=
  ⟨⟨1,fun _ _ => rfl⟩, rfl⟩

omit [Finite X] in
lemma locus (x : X → ℂ) : zClosureOver qbar {x} = zClosure (orbit x) := by
  unfold zClosureOver
  congr 1
  ext y
  simp only [Set.image_singleton, Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ,h,rfl⟩
    let g : Arch := { σ with commutes' := by simp }
    have e : Fix g := fun _ hz => h ⟨_,hz⟩
    exact ⟨⟨g,e⟩, rfl⟩
  · rintro ⟨⟨g,h⟩,rfl⟩
    exact ⟨g.toRingEquiv, fun z => h _ z.property, rfl⟩

lemma irred (x : X → ℂ) : ZIrreducible (orbit x) := by
  rw [← zIrreducible_zClosure_iff, ← locus]
  exact zIrreducible_zClosureOver_singleton x

def gen : Filter Auto where
  sets := {s | ∃ (X : Type) (_ : Finite X) (x : X → ℂ) (U : Set (X → ℂ)), ZOpen U ∧
    (orbit x ∩ U).Nonempty ∧ ∀ g : Auto, g.val ∘ x ∈ U → g ∈ s}
  univ_sets := ⟨Unit,inferInstance,0,_,zOpen_univ,⟨0, self_orbit _, trivial⟩,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨X,f,x,U,o,n,h⟩ sub
    exact ⟨X,f,x,U,o,n,fun g hg => sub (h g hg)⟩
  inter_sets := by
    rintro _ _ ⟨X,_,x,U,o,n,h⟩ ⟨Y,_,y,V,p,m,k⟩
    let z := Sum.elim x y
    let U' := (fun w : X ⊕ Y → ℂ => w ∘ Sum.inl) ⁻¹' U
    let V' := (fun w : X ⊕ Y → ℂ => w ∘ Sum.inr) ⁻¹' V
    have o' : ZOpen U' := o.preimage (regular_pi fun _ => regular_apply _)
    have p' : ZOpen V' := p.preimage (regular_pi fun _ => regular_apply _)
    refine ⟨_,inferInstance,z,_,o'.inter p',
      (irred z).isIrreducible.2 _ _ o'.isOpen p'.isOpen ?_ ?_,
      fun g hg => ⟨h g hg.1,k g hg.2⟩⟩
    · obtain ⟨_,⟨g,rfl⟩,a⟩ := n
      exact ⟨_,⟨g,rfl⟩,a⟩
    · obtain ⟨_,⟨g,rfl⟩,a⟩ := m
      exact ⟨_,⟨g,rfl⟩,a⟩

lemma closedSpace (M : Submodule ℂ (X → ℂ)) : ZClosed (M : Set (X → ℂ)) :=
  regular_id.vPi.zClosed_mem M

public theorem rich :
    ∃ u : Ultrafilter Auto, ∀ {X : Type} [Finite X] (x : X → ℂ) (A : Set (X → ℂ)),
      (∀ᶠ g : Auto in u, g.val ∘ x ∈ A) → hull x ≤ Submodule.span ℂ A := by
  have : gen.NeBot := by
    constructor
    rw [Ne, ← empty_mem_iff_bot]
    rintro ⟨_,_,_,_,_,⟨_,⟨g,rfl⟩,hg⟩,h⟩
    exact h g hg
  refine ⟨Ultrafilter.of gen, fun {X} _ x A h => Submodule.span_le.mpr ?_⟩
  intro y hy
  by_contra ne
  have hh : ∀ᶠ g in gen, g.val ∘ x ∉ Submodule.span ℂ A :=
    ⟨X,inferInstance,x,_,(closedSpace (Submodule.span ℂ A)).isClosed.isOpen_compl,
      ⟨y,hy,ne⟩,fun _ e => e⟩
  obtain ⟨g,hg,c⟩ := (h.and (hh.filter_mono (Ultrafilter.of_le _))).exists
  exact c (Submodule.subset_span hg)

lemma algebraic_span (x : X → ℂ) :
    x ∈ Submodule.span ℂ {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha} := by
  have sub : zClosureOver qbar {x} ⊆ (hull x : Set (X → ℂ)) := by
    rw [locus]
    exact zClosure_minimal Submodule.subset_span (closedSpace _)
  let A := {y | y ∈ zClosureOver qbar {x} ∧ IsRationalPoint qbar y}
  have mem : x ∈ zClosure A := by
    unfold A
    rw [zClosed_zClosureOver.zConstructible.zClosure_isRationalPoint definedOver_zClosureOver]
    exact subset_zClosure (subset_zClosureOver rfl)
  refine zClosure_minimal ?_ (closedSpace _) mem
  rintro y ⟨hy,h⟩
  exact Submodule.subset_span ⟨sub hy,
    fun i => isRationalPoint_iff_mem.mp (isRationalPoint_pi_iff.mp h i)⟩

public lemma map_alpha (σ : Arch) {z : ℂ} (h : z ∈ alpha) : σ z ∈ alpha :=
  mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp h).algHom σ.toAlgHom)

public theorem dense_hull (σ : Arch) (x : X → ℂ) :
    σ ∘ x ∈ closure ((fun y => σ ∘ y) '' {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}) := by
  suffices ∀ y ∈ Submodule.span ℂ {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha},
      σ ∘ y ∈ closure ((fun y => σ ∘ y) '' {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}) from
    this x (algebraic_span x)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z h => exact subset_closure ⟨z,h,rfl⟩
  | zero => exact subset_closure ⟨0,⟨(hull x).zero_mem,fun _ => alpha.zero_mem⟩,rfl⟩
  | add y z _ _ ih jh =>
      rw [show σ ∘ (y + z) = σ ∘ y + σ ∘ z from funext fun _ => map_add σ _ _]
      refine map_mem_closure₂ continuous_add ih jh ?_
      rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩ _ ⟨w,⟨hw,hw'⟩,rfl⟩
      exact ⟨v+w,⟨(hull x).add_mem hv hw,fun i => alpha.add_mem (hv' i) (hw' i)⟩,
        funext fun _ => map_add σ _ _⟩
  | smul a y _ ih =>
      rw [show σ ∘ (a • y) = σ a • (σ ∘ y) from funext fun _ => map_mul σ _ _]
      have hd : Dense (qbar : Set ℂ) := dense_of_I_mem I_mem
      refine map_mem_closure₂ continuous_smul (hd _) ih ?_
      rintro b hb _ ⟨v,⟨hv,hv'⟩,rfl⟩
      refine ⟨σ.symm b • v, ⟨(hull x).smul_mem _ hv,
        fun i => alpha.mul_mem (map_alpha _ hb) (hv' i)⟩, ?_⟩
      ext i
      simp

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
