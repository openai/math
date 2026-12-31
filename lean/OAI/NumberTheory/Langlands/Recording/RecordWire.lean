module

public import OAI.NumberTheory.Langlands.Recording.Record.RecordValid
public import OAI.NumberTheory.Langlands.Recording.Record.RecordWeight
public import OAI.NumberTheory.Langlands.Recording.Wire
import OAI.NumberTheory.Langlands.Recording.Layers.Valid.LayersArray
import OAI.NumberTheory.Langlands.Recording.MatchCost
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ScoreDirectSum

/-! # Event loss and wire displacement after recording -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac
open Equiv bipro

variable {C : Ac.{0}} {S J : Type} [Finite S]

lemma incl_event (X : S → C) (q : S → Perm J) [DecidableEq J] (i j : J) (s : S) :
    incl X s ≫ₐ event X q i j = if q s i = j then incl X s else 0 := by
  by_cases h : q s i = j <;> simp [event, h]

namespace Record

attribute [local instance_reducible] layers source

variable [Tensor C] {I L R : Type} [Finite I] [Finite L]
  (X : S → C) (p : S → Perm I)
  {A : Room I C} (P : A.PairLayers L) (r : Label S I L R)

lemma compatible_event (q : S → Perm J) (i j : J) :
    (layers X p P r).Compatible (layers X p P r) (event X q i j ▷ₐ A.slot)
      (fun z => event (out X p P r z) (fun a => q a.1.1) i j) := by
  classical
  intro z
  refine ⟨event (pre X p P r z) (fun a => q a.1.1) i j, ?_, ?_⟩
  · refine ext_out fun a => ?_
    erw [← Mor.seq_assoc, incl_layers_inc, ← Mor.seq_assoc, incl_event]
    rw [inc, tMap_seq_tMap, incl_event, Mor.seq_aid]
    split
    · exact (incl_layers_inc ..).symm
    · simp
  · refine ext_out fun a => ?_
    erw [← Mor.seq_assoc, incl_layers_read, Mor.seq_assoc, incl_event,
      ← Mor.seq_assoc (incl _ a), incl_event]
    split
    · exact (incl_layers_read ..).symm
    · simp

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]
  [LinearOrder L] [Fintype R] [LinearOrder R] {X P r} {F : Score (Sb (bipro X))}
  (hr : Ordered r) (hp : ∀ i j, (P i j).Valid)

include hr hp

public lemma eventLoss {q : S → Perm J} {δ : ℝ} (h : EventLoss F q δ) (z) :
    EventLoss (grade p P r F z) (fun a => q a.1.1) δ := by
  intro i j t
  rw [ge_grade _ _ _ hr hp, ge_grade _ _ _ hr hp, Mor.sends_iff_push]
  exact (compatible_event X p P r q i j).cut z
    (Mor.sends_iff_push.mp ((h i j t).cylinder (aid A.slot)))

variable [Finite J] [Nonempty J]

public lemma wire_cost (ha : A.Pos) (hx : 0 < len C (bipro X))
    (hf : F.L2) (q : S → Perm J) :
    ∑ z, weight X p P r z * wireCost (grade p P r F z) (fun a => q a.1.1) ^ 2 ≤
      wireCost F q ^ 2 := by
  let b := fun z => Recording.wire (out X p P r z) (fun a => q a.1.1)
  let f := tRight A.slot
  let e := f.biproIso (fun _ : J => bipro X)
  let w := Recording.wire X q
  let g := e.symm.trans ((w.tensor (.refl A.slot)).trans e)
  let G := (propagate A F).diag J
  have bound : ∑ z, ((grade p P r F z).diag J).d2
        ((b z).score ((grade p P r F z).diag J)) ^ 2 ≤
      G.d2 (g.score G) ^ 2 := by
    apply (valid_layers X p P r hr hp).array_displacement (hf.cylinder _)
    intro j i
    have eq : entry g.hom j i = f.map (event X q i j) := by
      rw [← wire_entry]
      exact f.biproIso_entry _ _ _
    erw [eq, show (fun z => entry (b z).hom j i) = _ from
      funext fun z => wire_entry _ _ _ _]
    exact compatible_event X p P r q i j
  have hpos := matchMotion.pos_slot ha
  have hc : G.nd2 (g.score G) = wireCost F q := by
    change g.cost G G = _
    have hG : G = e.score ((F.diag J).cylinder A.slot) :=
      Score.ext (funext fun t => (f.sub_prodPi (fun _ : J => F.ge t)).symm)
    erw [hG, ← IsoA.cost_square (w.tensor (.refl A.slot)) _ _ _ e e (by simp [g]),
      IsoA.tensor_cost _ _ _ _ hpos]
    rfl
  have hy : 0 < len C (bipro X ⊗ₒ A.slot) := by rw [len_tObj]; exact mul_pos hx hpos
  have hj : 0 < (Nat.card J : ℝ) := by exact_mod_cast Nat.card_pos
  rw [← hc]
  apply le_of_mul_le_mul_left _ (mul_pos hj hy)
  erw [← copies.len_eq, ← Sb.rk_top, Score.rk_mul_nd2_sq, Finset.mul_sum]
  refine le_trans ?_ bound
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc, weight, Sb.rk_top, copies.len_eq, mul_assoc (Nat.card J : ℝ), mul_div_cancel₀ _ hy.ne',
    ← copies.len_eq, ← Sb.rk_top, wireCost, Score.rk_mul_nd2_sq]

omit [Nonempty J] in
public lemma bit_cost (ha : A.Pos) (hx : 0 < len C (bipro X))
    (hf : F.L2) (q : S → Perm J) :
    ∑ z, weight X p P r z * bitCost (grade p P r F z) (fun a => q a.1.1) ^ 2 ≤
      bitCost F q ^ 2 :=
  wire_cost p hr hp ha hx hf (fun s => bit (q s))

end Record
end OAI.NumberTheory.Langlands.Recording
