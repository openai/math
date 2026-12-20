module

public import OAI.NumberTheory.ShaAV.Twist.Descent
import Mathlib.GroupTheory.Descent

/-!
# Weak Mordell-Weil and height descent

For a fixed multiplier, the rational points modulo multiples inject into the
finite set of killed cocycles (a set injection suffices, with arbitrary choices
of representatives and division points). With a height as well, use the mathlib
descent theorem of Stoll.
-/

public section
noncomputable section
namespace SAV.GAction

open OAI.NumberTheory.ShaFiniteness

variable {F : Amb} {X : Type*} [AddCommGroup X] {A : GAction F X} {m : ℕ}

lemma boundary_mem_killedSet (r : A.Regular) (pos : 0 < m) {y : X}
    (h : A.Defined F (m • y)) : A.boundary y ∈ A.killedSet m := by
  have hs : A.Smooth (m • y) := ⟨⊥, inferInstance, fun g _ => h.act_eq g⟩
  let T := (Twist.trivial A).shift (-y) ((r.smooth_nsmul_iff pos).mp hs).neg
  have e : T.coc = A.boundary y := by
    unfold T
    rw [Twist.shift_coc, Twist.trivial_coc, map_neg, zero_sub, neg_neg]
  exact ⟨T, fun g => by
    rw [e, boundary_apply, smul_sub, ← A.act_nsmul, h.act_eq, sub_self], e⟩

lemma LevelFinite.finiteIndex (s : A.LevelFinite) (r : A.Regular) (pos : 0 < m) :
    (nsmulAddMonoidHom (α := A.fixed F) m).range.FiniteIndex := by
  let Q := A.fixed F ⧸ (nsmulAddMonoidHom m).range
  rw [AddSubgroup.finiteIndex_iff_finite_quotient]
  choose y hy using fun q : Q => r.div m pos q.out.val
  let code (q : Q) : A.killedSet m :=
    ⟨A.boundary (y q), boundary_mem_killedSet r pos (by rw [hy]; exact q.out.property)⟩
  have : Finite (A.killedSet m) := s.finite_killed r pos
  apply Finite.of_injective code
  intro q q' he
  have eq : A.boundary (y q) = A.boundary (y q') := congrArg Subtype.val he
  have hd : A.Defined F (y q - y q') := fun g _ => by
    rw [← sub_eq_zero, ← boundary_apply, map_sub, eq, sub_self, Pi.zero_apply]
  rw [← q.out_eq, ← q'.out_eq]
  refine QuotientAddGroup.eq_iff_sub_mem.mpr ⟨⟨_, hd⟩, Subtype.ext ?_⟩
  change m • (y q - y q') = q.out.val - q'.out.val
  rw [smul_sub, hy, hy]

theorem LevelFinite.module_finite (s : A.LevelFinite) (r : A.Regular)
    (h : A.fixed F → ℝ) (nonneg : ∀ x, 0 ≤ h x)
    (quad : ∀ x y, h (x + y) + h (x - y) = 2 * (h x + h y))
    (finite : ∀ b, {x | h x ≤ b}.Finite) :
    Module.Finite ℤ (A.fixed F) := by
  have : Northcott h := ⟨finite⟩
  exact Module.Finite.iff_addGroup_fg.mpr (AddCommGroup.fg_of_descent' (C := 0)
    (s.finiteIndex r (by decide)) nonneg (fun x y => by rw [quad, sub_self, abs_zero]))

lemma module_finite_of_injective {K : Amb} {Y : Type*} [AddCommGroup Y] {B : GAction K Y}
    (h : F ≤ K) (fin : Module.Finite ℤ (B.fixed K))
    (f : X →+ Y) (inj : Function.Injective f)
    (hf : ∀ g x, f ((A.rest h).act g x) = B.act g (f x)) :
    Module.Finite ℤ (A.fixed F) := by
  have hd (x : A.fixed F) : B.Defined K (f x) := by
    have hx : A.Defined F x := x.property
    exact (((hx.mono h).rest h).map f hf)
  let j := (f.comp (A.fixed F).subtype).codRestrict (B.fixed K) hd
  exact Module.Finite.of_injective j.toIntLinearMap
    (fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)))

end SAV.GAction
