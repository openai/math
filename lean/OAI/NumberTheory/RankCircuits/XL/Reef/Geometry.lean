module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Transport
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve

variable {G : Type} [AddCommGroup G]


/-- Solutions of nP = Q. -/
abbrev Pull (n : ℕ) (Q : G) := {P : G // n • P = Q}

def Fibrous (G : Type) [AddCommGroup G] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ Q : G, Nat.card (Pull n Q) = n^2

/-- Characteristic-zero torsion result. Discharged in Reef. -/
class Geometry : Prop where
  fibrous {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] : Fibrous (Pt E)

namespace Pull
variable {H : Type} [AddCommGroup H] {n : ℕ} {Q : G}

def map (f : G →+ H) (P : Pull n Q) : Pull n (f Q) :=
  ⟨f P, by rw [← map_nsmul, P.prop]⟩

lemma map_injective {f : G →+ H} (hf : Function.Injective f) :
    Function.Injective (map (n := n) (Q := Q) f) :=
  fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))

end Pull

namespace Fibrous

variable {n : ℕ}

lemma finite (h : Fibrous G) (hn : n ≠ 0) (Q : G) : Finite (Pull n Q) :=
  Nat.finite_of_card_ne_zero (by rw [h n hn]; exact pow_ne_zero _ hn)

lemma divide (h : Fibrous G) (hn : n ≠ 0) (Q : G) : ∃ P, n • P = Q := by
  have hp : 0 < Nat.card (Pull n Q) := by rw [h n hn]; exact pow_pos (Nat.pos_of_ne_zero hn) _
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨P,P.prop⟩

lemma infinite (h : Fibrous G) : Infinite G := by
  refine ⟨fun _ => ?_⟩
  have hle := Nat.card_le_card_of_injective (α := Pull (Nat.card G+1) (0:G))
    Subtype.val Subtype.val_injective
  rw [h _ (Nat.succ_ne_zero _)] at hle
  nlinarith

lemma fill {T : Type} (h : Fibrous G) (hn : n ≠ 0) (f : T → G)
    (hc : Nat.card T = n^2) (hf : Function.Injective f)
    {Q : G} (hQ : ∀ t, n • f t = Q)
    {P : G} (hP : n • P = Q) : ∃ t, f t = P := by
  let g : T → Pull n Q := fun t => ⟨f t, hQ t⟩
  have := Nat.finite_of_card_ne_zero (α := T) (by rw [hc]; exact pow_ne_zero _ hn)
  have := h.finite hn Q
  obtain ⟨e⟩ := Finite.card_eq.mp (hc.trans (h n hn Q).symm)
  have hg : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  obtain ⟨t,ht⟩ := (Finite.injective_iff_surjective_of_equiv e).mp hg ⟨P,hP⟩
  exact ⟨t, congrArg Subtype.val ht⟩

lemma reflect {H : Type} [AddCommGroup H] (h : Fibrous G) (h' : Fibrous H)
    (hn : n ≠ 0) (f : G →+ H) (hf : Function.Injective f)
    {Q : G} {P : H} (hP : n • P = f Q) :
    ∃ P', n • P' = Q ∧ f P' = P := by
  obtain ⟨P', hP'⟩ := h'.fill hn (fun R : Pull n Q => f R) (h n hn Q)
    (hf.comp Subtype.val_injective) (fun R => (Pull.map f R).prop) hP
  exact ⟨P',P'.prop,hP'⟩

end Fibrous
end OAI.NumberTheory.RankCircuits.XL.Reef
