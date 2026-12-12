module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Additive

/-!
# Scalar actions and kernels

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

/-- A specified element acts by a specified scalar. -/
def Acts (g : G) (c : k) : Prop := A.ρ g = c • 1

namespace Acts

variable {A B} {g : G} {c d : k}

lemma apply (h : A.Acts g c) (x : A.V) : A.ρ g x = c • x := by rw [h]; rfl

lemma character (h : A.Acts g c) : A.character g = c * A.dim := by
  rw [character_apply, h, map_smul, LinearMap.trace_one]; rfl

lemma mul_character (h : A.Acts g c) (t : G) : A.character (g*t) = c * A.character t := by
  rw [character_apply, map_mul, h, smul_mul_assoc, one_mul, map_smul]; rfl

lemma character_mul (h : A.Acts g c) (t : G) : A.character (t*g) = c * A.character t := by
  rw [character_mul_comm, h.mul_character]

lemma mul (h : A.Acts g c) {t : G} (h' : A.Acts t d) : A.Acts (g*t) (c*d) := by
  rw [Acts, map_mul, h, h', smul_mul_assoc, one_mul, smul_smul]

lemma conj (h : A.Acts g c) (t : G) : A.Acts (t*g*t⁻¹) c := by
  rw [Acts, map_mul, map_mul, h, mul_smul_comm, mul_one,
    smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one]

lemma sub (h : B.Acts g c) (f : A.Hom B) (hf : Function.Injective f) :
    A.Acts g c :=
  LinearMap.ext fun x => hf (by
    change f (A.ρ g x) = f (c • x)
    rw [map_smul, f.map_rho, h.apply])


lemma unique (h : A.Acts g c) (h' : A.Acts g d) (hp : 0 < A.dim) : c = d := by
  have := A.dim_pos_iff.mp hp
  exact (algebraMap k (Module.End k A.V)).injective (h.symm.trans h')

lemma nonzero (h : A.Acts g c) (hp : 0 < A.dim) : c ≠ 0 := by
  have := A.dim_pos_iff.mp hp
  intro e
  exact (Group.isUnit g).map A.ρ |>.ne_zero (by rw [h, e, zero_smul])

lemma inv (h : A.Acts g c) : A.Acts g⁻¹ c⁻¹ := by
  by_cases e : A.dim = 0
  · have := A.dim_eq_zero_iff.mp e
    exact Subsingleton.elim ..
  have hn := h.nonzero (Nat.pos_of_ne_zero e)
  apply smul_right_injective _ hn
  beta_reduce
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul,
    ← map_one A.ρ, ← mul_inv_cancel g, map_mul, h, smul_mul_assoc, one_mul]

variable [IsTopologicalGroup G]

lemma dual (h : A.Acts g c) : A.dual.Acts g c⁻¹ :=
  LinearMap.ext fun f => LinearMap.ext fun x => by
    change Module.Dual k A.V at f
    change f (A.ρ g⁻¹ x) = c⁻¹ • f x
    rw [h.inv.apply, map_smul]

lemma prod (h : A.Acts g c) (h' : B.Acts g c) : (A.prod B).Acts g c :=
  LinearMap.ext fun x => Prod.ext (h.apply x.1) (h'.apply x.2)


lemma tensor (h : A.Acts g c) (h' : B.Acts g d) :
    (A.tensor B).Acts g (c*d) := by
  change TensorProduct.map (A.ρ g) (B.ρ g) = _
  rw [h, h', TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    TensorProduct.map_one, smul_smul]

end Acts

theorem acts_iff {g : G} {c : k} :
    A.Acts g c ↔ ∀ x, A.ρ g x = c • x :=
  ⟨fun h => h.apply, fun h => LinearMap.ext h⟩

@[simp] theorem acts_one {g : G} : A.Acts g 1 ↔ g ∈ A.ρ.ker := by
  rw [Acts, one_smul]; rfl

theorem acts_neg_one {g : G} : A.Acts g (-1) ↔ A.ρ g = -1 := by
  rw [Acts, neg_smul, one_smul]

@[simp] theorem acts_null (g : G) (c : k) : (null k G).Acts g c := by
  have := (null k G).dim_eq_zero_iff.mp dim_null
  exact Subsingleton.elim ..

theorem stable_acts [IsTopologicalGroup G] (g : G) (c : k) :
    Stable (fun A => A.Acts g c) :=
  ⟨acts_null g c, Acts.prod, Acts.sub⟩

@[simp] theorem ker_null : (null k G).ρ.ker = ⊤ := by
  ext g
  exact iff_of_true ((acts_one _).mp (acts_null g 1)) trivial

theorem stable_ker [IsTopologicalGroup G] (N : Subgroup G) :
    Stable (fun A : Artin k G => N ≤ A.ρ.ker) :=
  ⟨by simp, fun h h' => by rw [ker_prod]; exact le_inf h h',
    fun h f hf => le_trans h (ker_le_of_injective f hf)⟩

variable {A B} in
theorem ker_congr [IsTopologicalGroup G] [CompactSpace G] [CharZero k]
    (h : A.character = B.character) : A.ρ.ker = B.ρ.ker :=
  ker_iso (isoOfCharacter h)


@[simp] theorem ker_dual [IsTopologicalGroup G] :
    A.dual.ρ.ker = A.ρ.ker := by
  ext g
  rw [← acts_one, ← acts_one]
  refine ⟨fun h => ?_, fun h => by simpa only [inv_one] using h.dual⟩
  apply (A.acts_iff).mpr
  intro x
  rw [one_smul]
  apply (Module.evalEquiv k A.V).injective
  apply LinearMap.ext
  intro f
  have := h.inv.apply f
  rw [inv_one, one_smul] at this
  have := congrArg (fun l : Module.Dual k A.V => l x) this
  change f (A.ρ g⁻¹⁻¹ x) = _ at this
  rwa [inv_inv] at this


theorem acts_of_dim_one (h : A.dim = 1) (g : G) : A.Acts g (A.character g) := by
  have := A.dim_pos_iff.mp (by omega)
  have e : Module.finrank k (Module.End k A.V) = 1 :=
    (Module.finrank_linearMap k k A.V A.V).trans (by change A.dim * A.dim = 1; rw [h, mul_one])
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' 1 one_ne_zero).mp e (A.ρ g)
  have ha : A.Acts g c := hc.symm
  rw [ha.character, h, Nat.cast_one, mul_one]; exact ha


namespace Irred

variable {A}

theorem le_ker_of_fixed (h : A.Irred) (N : Subgroup G) [N.Normal]
    {x : A.V} (hne : x ≠ 0) (hx : ∀ g ∈ N, A.ρ g x = x) : N ≤ A.ρ.ker := by
  let W : Subrepresentation A.ρ :=
    ⟨(A.restrict N).ρ.invariants, fun g _ hx => A.ρ.le_comap_invariants N g hx⟩
  obtain hb|ht := (A.irred_iff.mp h).2 W
  · have : x ∈ W.toSubmodule := fun g => hx g g.prop
    rw [hb] at this
    exact (hne this).elim
  · intro g hg
    refine LinearMap.ext fun y => ?_
    have : y ∈ W.toSubmodule := ht.symm ▸ Submodule.mem_top
    exact this ⟨g,hg⟩


variable [IsAlgClosed k]


theorem exists_acts (h : A.Irred) {g : G} (hg : ∀ t, Commute (A.ρ g) (A.ρ t)) :
    ∃ c : k, A.Acts g c := by
  let f : A.Hom A := ⟨A.ρ g, fun t => hg t⟩
  obtain ⟨c,hc⟩ := h.scalar f
  exact ⟨c, congrArg IntertwiningMap.toLinearMap hc⟩

theorem exists_acts_center (h : A.Irred) {g : G} (hg : g ∈ Subgroup.center G) :
    ∃ c : k, A.Acts g c :=
  h.exists_acts (fun t => Commute.map ((Subgroup.mem_center_iff.mp hg t).symm) A.ρ)

theorem dim_of_rho_comm (h : A.Irred) (hc : ∀ g t, Commute (A.ρ g) (A.ρ t)) :
    A.dim = 1 := by
  have := h.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
  let W : Subrepresentation A.ρ :=
    ⟨Submodule.span k {x}, fun g y hy => by
      obtain ⟨c,hc⟩ := h.exists_acts (hc g)
      rw [hc.apply]
      exact Submodule.smul_mem _ _ hy⟩
  obtain hb|ht := (A.irred_iff.mp h).2 W
  · exact (hx (Submodule.span_singleton_eq_bot.mp hb)).elim
  · exact (finrank_eq_one_iff_of_nonzero x hx).mpr ht

theorem dim_of_commutator_le (h : A.Irred) (hc : commutator G ≤ A.ρ.ker) : A.dim = 1 := by
  apply h.dim_of_rho_comm
  intro g t
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, MonoidHom.eq_iff]
  apply hc
  nth_rw 2 [← inv_inv g]
  nth_rw 2 [← inv_inv t]
  rw [mul_inv_rev, ← mul_assoc]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Irred

end Artin

end OAI.NumberTheory.Transcendence
