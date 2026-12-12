module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerRelative
public import OAI.NumberTheory.Transcendence.Arith.Artin.Span

/-!
# Brauer induction of prescribed parity

Relative Brauer induction tests d on subgroups containing the center.
Thus projection to a specified sign under a central involution tests
only characters of that sign.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Arith

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- Relative Brauer induction in subgroup form. -/
lemma span
    (N : Subgroup G) (hn : commutator G ≤ N)
    (S : AddSubgroup (G → qbar))
    (ht : ∀ H : Subgroup G, Subgroup.center G ≤ H → ∀ χ : CFT.Char H,
      (∃ t : H, t.val ∈ N ∧ χ t ≠ 1) →
      χ.toArtin.pushSub.character ∈ S)
    (A : Artin qbar G) (ha : A.Irred) (hk : ¬N ≤ A.ρ.ker) :
    A.character ∈ S := by
  let q := QuotientAddGroup.mk' S
  refine (QuotientAddGroup.eq_zero_iff _).mp
    (relative N hn (fun A => q A.character) ?_ ?_ A ha hk)
  · exact {
      base := by rw [character_null,map_zero]
      congr := fun he => congrArg q he
      prod := fun _ _ => by rw [character_prod,map_add]
    }
  · exact fun H hz χ hx => (QuotientAddGroup.eq_zero_iff _).mpr (ht H hz χ hx)


lemma span_neg
    (N : Subgroup G) (hn : commutator G ≤ N)
    (c : G) (hc : c ∈ Subgroup.center G) (hinv : c * c = 1)
    (S : AddSubgroup (G → qbar))
    (ht : ∀ (H : Subgroup G) (hz : Subgroup.center G ≤ H) (χ : CFT.Char H),
      χ ⟨c,hz hc⟩ = -1 →
      (∃ t : H, t.val ∈ N ∧ χ t ≠ 1) →
      χ.toArtin.pushSub.character ∈ S)
    (A : Artin qbar G) (ha : A.Irred) (hk : ¬N ≤ A.ρ.ker)
    (ho : A.Acts c (-1)) :
    A.character ∈ S := by
  let p : (G → qbar) →+ (G → qbar) := {
    toFun f x := (f x - f (c*x)) / 2
    map_zero' := by ext; simp
    map_add' := by intros; funext; simp only [Pi.add_apply]; ring
  }
  have fix (B : Artin qbar G) (hb : B.Acts c (-1)) : p B.character = B.character := by
    funext x
    change (_ - B.character (c*x)) / 2 = _
    rw [hb.mul_character]; ring
  rw [← fix A ho]
  refine span N hn (S.comap p) ?_ A ha hk
  intro H hz χ hx
  change p _ ∈ S
  let y : H := ⟨c,hz hc⟩
  have e : χ.toArtin.pushSub.Acts c (χ y) := (χ.acts y).push H.subtype hc
  have ey : χ y ^ 2 = (1:qbar)^2 := by
    rw [sq, ← map_mul, show y*y=1 from Subtype.ext hinv, map_one, one_pow]

  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ey with h|h
  · have : p χ.toArtin.pushSub.character = 0 := by
      funext x
      change (_ - χ.toArtin.pushSub.character (c*x)) / 2 = 0
      rw [e.mul_character,h,one_mul,sub_self,zero_div]
    rw [this]
    exact S.zero_mem
  · rw [h] at e
    rw [fix _ e]
    exact ht H hz χ h hx

end Artin.Brauer

end OAI.NumberTheory.Transcendence
