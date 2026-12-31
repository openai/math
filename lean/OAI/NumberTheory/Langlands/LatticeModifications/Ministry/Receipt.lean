module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Settled
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bonus
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WarmReflect

/-!
# Settling wheel receipts

Literal validity of the scale knob. Complete settlement
for decreasing, deep and translated prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : PIT.Station I}

abbrev readAt (A : I → Tokens) (P : PIT.Plate L) (i) := P.cut i (A i)

namespace Floor
open Holders
open Pillar (snow blanket)

variable {Q : Floor r h e} {m : I → Marker} {A : I → Tokens}
  {a b : s.Pair → ℝ}

/-- Scalar knob at the literal scale. -/
abbrev knob (h : Holders L) (t : ℝ) : Scalars L := fun i => (h i).alpha t

namespace Scaled
variable (s' : Q.Scaled)
include s'

lemma translate (t) : h.translate (t / Q.W) = knob h t := by
  have pos : 0 < Q.W := lt_of_lt_of_le zero_lt_one s'.width
  funext i
  change (h i).alpha _ = _
  rw [s'.exact_width,mul_div_cancel₀ _ pos.ne']

lemma power (n : ℕ) (i) (X) :
    (knob h (n * Q.W) i).app X = snow ((L i).τ.app X) n := by
  have pos : 0 ≤ Q.W := zero_le_one.trans s'.width
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact s'.zero i le_rfl _
  | succ n ih =>
    change ((h i).alpha _).app _ = _
    rw [Nat.cast_succ,add_one_mul,
      s'.add i (mul_nonneg (Nat.cast_nonneg n) pos) pos X,snow,← ih]
    have : (h i).alpha Q.W = (L i).τ := by
      rw [← s'.exact_width i, (s'.sleeve i).alpha]
    rw [this]


lemma blanket_eq (n : ℕ) :
    blanket L (fun _ => n) =
      (⊤ : PIT.Plate L).push (h.translate (n * Q.W / Q.W)) := by
  rw [s'.translate]
  funext i A
  change (snow _ n).range = ((knob h _ i).app _).push ⊤
  rw [s'.power,Mor.push_top]

lemma depth (ha : SmallFee a) : ∃ n : ℕ, ∀ x, a x ≤ n * Q.W := by
  obtain ⟨k,_,w⟩ := ha.bound
  obtain ⟨n,u⟩ := exists_nat_gt k
  exact ⟨n,fun x => (w x).trans (u.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) s'.width))⟩

end Scaled

namespace Operating
variable [PrintingKit]
variable (o : Q.Operating)
include o

lemma anti (z : PaidPage r A m) (ha : SmallFee a) (hb : SmallFee b) (l : b ≤ a) :
    Settled r h m (readAt A (Q.screen a)) (readAt A (Q.screen b)) :=
  ⟨_,_,o.basic.frames a A,o.basic.frames b A,o.basic.tag_anti z ha hb l⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma scale (z : PaidPage r A m) (ha : SmallFee a) (hb : SmallFee b)
    {t : ℝ} (ht : 0 ≤ t) (eq : Epic.Crate.eraseFee b t = a) :
    Settled r h m (readAt A ((Q.screen a).push (knob h t))) (readAt A (Q.screen b)) ∧
    Settled r h m (readAt A ((Q.screen b).pull (knob h t))) (readAt A (Q.screen a)) := by
  have u := o.basic.uses z.toPlainPage
  have x := o.basic.charge z.toPlainPage ha
  have y := (o.basic.charge z.toPlainPage hb).pull u ht
  have s := o.basic.frames a A
  have t' := o.basic.frames b A
  rw [← o.scaled.translate]
  constructor
  · refine ⟨_,_,s.push (t / Q.W),t',?_⟩
    exact (Pillar.Cash.light_gc _ _ _).mpr (o.basic.light z x y eq.le)
  · exact ⟨_,_,t'.pull (t / Q.W),s,o.basic.light z y x eq.ge⟩

lemma deep (z : PaidPage r A m) (ha : SmallFee a) {n : ℕ} (l : ∀ x, a x ≤ n * Q.W) :
    Settled r h m (readAt A (blanket L (fun _ => n))) (readAt A (Q.screen a)) := by
  rw [o.scaled.blanket_eq]
  have pos : 0 ≤ Q.W := zero_le_one.trans o.scaled.width
  have x := (o.basic.uses z.toPlainPage).line (mul_nonneg (Nat.cast_nonneg n) pos)
  have y := o.basic.charge z.toPlainPage ha
  rw [← Holders.push_top] at x
  exact ⟨_,_, (shows_top o.basic.valid).push (n * Q.W / Q.W),
    o.basic.frames a A,o.basic.light z x y l⟩

end Operating
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
