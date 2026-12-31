module

public import OAI.NumberTheory.Langlands.GM.Component
public import OAI.NumberTheory.Langlands.FRep.Algebraic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Blocks

/-!
# Building a maximal torus from a general element
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module LAG GM
variable {k G : Type} [Field k] [Group G] [Coord k G] {X : FRep k G}
  {s : G} {T : Subgroup G}

/-- Used inside a matrix group with X tautological. -/
structure Torus (X : FRep k G) (T : Subgroup G) : Prop where
  closed : ZClosed k (T : Set G)
  irred : ZIrred k (T : Set G)
  split : Split X T.subtype

theorem closed_scalar (h : X.Algebraic) : ZClosed k (scalar X s : Set G) := by
  let U (v : X) : Submodule k (End k X) :=
    Submodule.comap (LinearMap.applyₗ v) (Submodule.span k {v})
  have e : (scalar X s : Set G) =
      ⋂ x : k, ⋂ v : X, ⋂ (_ : X.ρ s v = x • v), X.ρ ⁻¹' (U v : Set (End k X)) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, U,
      Submodule.mem_comap, Submodule.mem_span_singleton]
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun _ => eq_comm
  rw [e]
  exact zClosed_iInter fun _ => zClosed_iInter fun _ => zClosed_iInter fun _ =>
    (zClosed_submodule k _).preimage h.regular

theorem regular_weight (h : X.Algebraic) {χ} (hx : χ ∈ weights X T.subtype) :
    Regular k χ := by
  obtain ⟨v,hv,e⟩ := hx
  obtain ⟨p,hp⟩ := Projective.exists_dual_eq_one k hv
  have z : χ = (fun g => p (X.ρ g v)) ∘ T.subtype := by
    ext t
    rw [Function.comp_apply, e, map_smul, hp, smul_eq_mul, mul_one]
  rw [z]
  exact (h v p).comp (regular_subgroup_subtype T)

/-- Some element has at least as many distinct eigenvalues as the torus has weights. -/
theorem Torus.exists_many (tor : Torus X T) (h : X.Algebraic) :
    ∃ g : G, Nat.card (weights X T.subtype) ≤ Nat.card (values X g) := by
  let W := weights X T.subtype
  let : Finite W := tor.split.finite
  suffices ∃ t : T, Function.Injective (fun x : W => x.val t) by
    obtain ⟨t,ht⟩ := this
    exact ⟨_, Nat.card_le_card_of_injective
      (fun x : W => (⟨_,mem_of_weight x.property t⟩ : values X (T.subtype t)))
      (fun _ _ e => ht (congrArg Subtype.val e))⟩
  by_contra! no
  let P := {p : W × W // p.1 ≠ p.2}
  let S (p : P) := {t : T | p.val.1.val t = p.val.2.val t}
  obtain ⟨p,hp⟩ := (zIrred_univ_subtype_iff.mpr tor.irred).subset_of_iUnion
    (a := S) (fun p => zClosed_eq (regular_weight h p.val.1.property)
      (regular_weight h p.val.2.property)) (by
        intro t _
        obtain ⟨a,b,e,n⟩ := Function.not_injective_iff.mp (no t)
        exact Set.mem_iUnion.mpr ⟨⟨⟨a,b⟩,n⟩,e⟩)
  exact p.property (Subtype.ext (funext fun t => hp (Set.mem_univ t)))

def Most (X : FRep k G) (s : G) : Prop :=
  ∀ g, Nat.card (values X g) ≤ Nat.card (values X s)

theorem exists_torus [RegularGroup k G] [Affine k G] (h : X.Algebraic)
    (hs : Split X (fun _ : Unit => s)) (st : Stable X s) (m : Most X s) :
    ∃ T, Maximal (Torus X) T ∧ Aligned X s T := by
  let T := idComp k (scalar X s)
  have tor : Torus X T :=
    ⟨zClosed_idComp (closed_scalar h), zIrred_idComp, scalar_split hs idComp_le⟩
  obtain ⟨n,pos,-,mem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (H := T) (K := scalar X s) Subgroup.IsFiniteRelIndex.relIndex_ne_zero scalar_self
  have a (U) (u : Torus X U) (le : T ≤ U) : Aligned X s U := by
    obtain ⟨g,hg⟩ := u.exists_many h
    exact aligned_of_full hs st u.split pos (le mem.1) (hg.trans (m g))
  exact ⟨T, ⟨tor,fun U u le => le_idComp (a U u le).le u.irred⟩, a T tor le_rfl⟩
