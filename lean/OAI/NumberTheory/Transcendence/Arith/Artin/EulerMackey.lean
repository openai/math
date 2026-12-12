module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Rank

/-!
# Mackey for invariants

Restrict an induction to D and take D-invariants. Evaluation on
double coset representatives identifies with the product of spaces
of subgroup invariants.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k G H ι : Type} [Field k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H]
  (A : Artin k H) (f : H →* G) (ho : IsOpenMap f)
  (D : Subgroup G)
  (r : ι → G) (S : ι → Subgroup H)

private lemma right_fixed (v : (A.coind f ho).invariants D) (g : G) (d : D) :
    A.eval f ho (g*d) v.val = A.eval f ho g v.val := by
  rw [← eval_rho, ((A.coind f ho).mem_invariants D).mp v.prop _ d.prop]

lemma finrank_coind_invariants [Fintype ι]
    (cover : ∀ g, ∃ (i : ι) (h : H) (d : D), f h * (r i * d) = g)
    (stab : ∀ i j h, (r j)⁻¹ * (f h * r i) ∈ D ↔ i = j ∧ h ∈ S i) :
    Module.finrank k ((A.coind f ho).invariants D) =
      ∑ i, Module.finrank k (A.invariants (S i)) := by
  have hv (v : (A.coind f ho).invariants D) (i : ι) :
      A.eval f ho (r i) v.val ∈ A.invariants (S i) := by
    rw [mem_invariants]
    intro h hh
    simpa only [mul_inv_cancel_left, eval_mul] using
      right_fixed A f ho D v (r i) ⟨_,(stab i i h).mpr ⟨rfl,hh⟩⟩
  let T : ((A.coind f ho).invariants D) →ₗ[k] (∀ i, A.invariants (S i)) := {
    toFun v i := ⟨_, hv v i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  suffices b : Function.Bijective T from
    (LinearEquiv.ofBijective T b).finrank_eq.trans (Module.finrank_pi_fintype k)
  constructor
  · intro v v' e
    refine Subtype.ext (A.eval_ext f ho fun g => ?_)
    obtain ⟨i,h,d,rfl⟩ := cover g
    rw [eval_mul,eval_mul,right_fixed,right_fixed]
    exact congrArg (A.ρ h) (congrArg Subtype.val (congrFun e i))
  intro x
  have cover' := cover
  choose i h d hd using cover'
  let F (g : G) := A.ρ (h g) (x (i g)).val
  have spec (j : ι) (t : H) (u : D) :
      F (f t * (r j * u)) = A.ρ t (x j).val := by
    generalize he : f t * (r j * u) = g
    have ht : i g = j ∧ t⁻¹ * h g ∈ S (i g) := by
      rw [← stab, map_mul, map_inv]
      have eq : (r j)⁻¹ * ((f t)⁻¹ * f (h g) * r (i g)) = u.val * (d g).val⁻¹ := by
        apply (mul_right_cancel (b := (d g).val))
        simp only [mul_assoc,hd,inv_mul_cancel,mul_one]
        rw [inv_mul_eq_iff_eq_mul,inv_mul_eq_iff_eq_mul,he]
      rw [eq]
      exact (u * (d g)⁻¹).prop
    rw [← ht.1]
    have := (A.mem_invariants _).mp (x (i g)).prop _ ht.2
    nth_rw 1 [← this, ← rho_mul_apply, mul_inv_cancel_left]
  have hf (t : H) (g : G) : F (f t * g) = A.ρ t (F g) := by
    obtain ⟨j,s,u,rfl⟩ := cover g
    rw [spec, ← mul_assoc, ← map_mul,spec,rho_mul_apply]
  let v : (A.coind f ho).V := ⟨F,hf⟩
  have hv : v ∈ (A.coind f ho).invariants D := by
    intro u
    refine Subtype.ext (funext fun g => ?_)
    change F (g * u) = F g
    obtain ⟨j,s,t,rfl⟩ := cover g
    rw [spec,mul_assoc,mul_assoc]
    exact spec j s (t*u)
  refine ⟨⟨v,hv⟩,funext fun j => Subtype.ext ?_⟩
  change F (r j) = _
  simpa using spec j 1 1

end Artin

end OAI.NumberTheory.Transcendence
