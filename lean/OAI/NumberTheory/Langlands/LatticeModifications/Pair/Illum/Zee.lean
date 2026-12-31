module
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.ConcreteBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails

/-! # Inverting cut arrows -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {H : Heart} {Y : Mint H} (y : Y.Tails)
local notation "P" => Y.metal.price
local notation "C" => Y.metal.C.triCat
variable {A B W : Y.metal.C.triCat} {f : A ⟶ B} {g : B ⟶ W}
include y

omit y in
private lemma tail_zero (h : (P).Low (-1/2) W) : IsZeroA (Y.H0 ((C).pack W)) :=
  Y.pay.map_isZero ((P).H_zero_low _ h)

lemma tails_inc (h : (C).tri f g) (lo : (P).Low (-1/2) W) :
    (Y.H0.map ((C).packMor f)).IsIso := by
  obtain ⟨_,s⟩ := (C).exists_loop W
  obtain ⟨_,h'⟩ := h.rot' s
  rw [Mor.isIso_iff,(y.zeroth.exact h').monic_iff,(y.zeroth.exact h).epic_iff]
  exact ⟨(tail_zero ((P).low_shift s lo (by norm_num))).eq_from _,
    (tail_zero lo).eq_to _⟩

lemma tails_proj (h : (C).tri f g) (hi : (P).High (-1/2+1) A) :
    (Y.H0.map ((C).packMor g)).IsIso := by
  rw [Mor.isIso_iff,(y.zeroth.exact h).monic_iff]
  exact ⟨(Y.pay.map_isZero ((P).H_zero_high _ hi)).eq_from _,
    y.zeroth.epic h ((P).high_mono hi (by norm_num))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
