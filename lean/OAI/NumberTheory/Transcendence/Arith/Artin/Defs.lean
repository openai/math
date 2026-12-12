module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation Filter Topology

/-- An open-kernel representation. -/
structure Artin (k G : Type) [Field k] [Group G] [TopologicalSpace G] where
  V : Type
  [add : AddCommGroup V]
  [module : Module k V]
  [finite : Module.Finite k V]
  ρ : Representation k G V
  isOpen_ker : IsOpen (ρ.ker : Set G)

namespace Artin

attribute [instance] add module finite

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  (A B : Artin k G)

def dim : ℕ := Module.finrank k A.V
def character : G → k := A.ρ.character

abbrev Irred : Prop := IsIrreducible A.ρ
abbrev Hom := IntertwiningMap A.ρ B.ρ
abbrev Iso := Representation.Equiv A.ρ B.ρ

/-- Character inner product, defined as Hom dimension. -/
def pair : ℕ := Module.finrank k (A.Hom B)

@[simp] theorem character_one : A.character 1 = A.dim := A.ρ.char_one

theorem character_iso (e : A.Iso B) :
    A.character = B.character := char_iso e

theorem eventually_one : ∀ᶠ g in 𝓝 1, A.ρ g = 1 :=
  A.isOpen_ker.mem_nhds (A.ρ.ker.one_mem)

@[implicit_reducible]
def comp (f : H →* G) (hf : Continuous f) : Artin k H where
  V := A.V
  ρ := A.ρ.comp f
  isOpen_ker := A.isOpen_ker.preimage hf

@[simp] theorem character_comp (f : H →* G) (hf : Continuous f) (h : H) :
    (A.comp f hf).character h = A.character (f h) := rfl

@[implicit_reducible]
def restrict (S : Subgroup G) : Artin k S :=
  A.comp S.subtype continuous_subtype_val

@[simp] theorem character_restrict (S : Subgroup G) (g : S) :
    (A.restrict S).character g = A.character g := rfl

section constructors
variable [IsTopologicalGroup G]

@[implicit_reducible]
def prod : Artin k G where
  V := A.V × B.V
  ρ := A.ρ.prod B.ρ
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one, B.eventually_one] with g hg hg'
    change (A.ρ g).prodMap (B.ρ g) = 1
    rw [hg,hg']
    rfl

@[simp] theorem character_prod : (A.prod B).character = A.character + B.character :=
  funext fun g => LinearMap.trace_prodMap' (A.ρ g) (B.ρ g)

@[implicit_reducible]
def dual : Artin k G where
  V := Module.Dual k A.V
  ρ := A.ρ.dual
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change A.ρ.dual g = 1
    have h : A.ρ g⁻¹ = 1 := A.ρ.ker.inv_mem hg
    rw [dual_apply, h]; rfl

@[simp] theorem character_dual (g : G) :
    A.dual.character g = A.character g⁻¹ := A.ρ.char_dual g

@[implicit_reducible]
def tensor : Artin k G where
  V := TensorProduct k A.V B.V
  ρ := A.ρ.tprod B.ρ
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one, B.eventually_one] with g hg hg'
    change (A.ρ.tprod B.ρ) g = 1
    rw [tprod_apply, hg, hg', TensorProduct.map_one]

@[simp] theorem character_tensor :
    (A.tensor B).character = A.character * B.character :=
  char_tensor A.ρ B.ρ

end constructors

variable (k G) in
@[ext] structure Irr where
  character : G → k
  exists_rep : ∃ A : Artin k G, A.Irred ∧ A.character = character

namespace Irr

def ofRep (hr : A.Irred) : Irr k G :=
  ⟨A.character, _, hr, rfl⟩

def rep (i : Irr k G) : Artin k G := i.exists_rep.choose

instance irred (i : Irr k G) : i.rep.Irred := i.exists_rep.choose_spec.1

@[simp] theorem character_rep (i : Irr k G) :
    i.rep.character = i.character := i.exists_rep.choose_spec.2

end Irr

def mult (i : Irr k G) : ℕ := i.rep.pair A

section
variable (f : G →* H)

/-- Evaluate at chosen coset representatives (inverted, since coindV uses right action). -/
def atReps : coindV f A.ρ →ₗ[k] ((H ⧸ f.range) → A.V) where
  toFun x t := x.val (t.out)⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace H] in
theorem atReps_injective : Function.Injective (A.atReps f) := by
  intro x y h
  apply Subtype.ext
  funext a
  let t : H ⧸ f.range := (a⁻¹ : H)
  obtain ⟨g,hg⟩ : a * t.out ∈ f.range := by
    simpa only [inv_inv] using (QuotientGroup.eq (a := a⁻¹)).mp t.out_eq.symm
  have e : a = f g * t.out⁻¹ := by rw [hg, mul_inv_cancel_right]
  have d : x.val (t.out)⁻¹ = y.val (t.out)⁻¹ := congrFun h t
  rw [e, x.prop, y.prop, d]

variable [IsTopologicalGroup H] [CompactSpace H]

theorem coind_isOpen_ker (hf : IsOpenMap f) :
    IsOpen ((Representation.coind f A.ρ).ker : Set H) := by
  have := f.range.quotient_finite_of_isOpen hf.isOpen_range
  have he : ∀ᶠ h in 𝓝 (1 : H), ∀ t : H ⧸ f.range, t.out⁻¹ * h * t.out ∈
      f '' (A.ρ.ker : Set G) := by
    apply eventually_all.mpr
    intro t
    exact ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
      ((hf _ A.isOpen_ker).mem_nhds ⟨1, A.ρ.ker.one_mem, by simp⟩)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [he] with h hh
  change Representation.coind f A.ρ h = 1
  refine LinearMap.ext fun x => A.atReps_injective f ?_
  funext t
  obtain ⟨g, hg, e⟩ := hh t
  change A.ρ g = 1 at hg
  change x.val (t.out⁻¹ * h) = x.val t.out⁻¹
  rw [show t.out⁻¹ * h = f g * t.out⁻¹ by rw [e, mul_inv_cancel_right], x.prop, hg]
  rfl

/-- Coinduction, in particular induction from open subgroups. -/
@[implicit_reducible]
def coind (hf : IsOpenMap f) : Artin k H where
  V := coindV f A.ρ
  finite := by
    have := f.range.quotient_finite_of_isOpen hf.isOpen_range
    exact Module.Finite.of_injective _ (A.atReps_injective f)
  ρ := Representation.coind f A.ρ
  isOpen_ker := A.coind_isOpen_ker f hf

end

end Artin

end OAI.NumberTheory.Transcendence
