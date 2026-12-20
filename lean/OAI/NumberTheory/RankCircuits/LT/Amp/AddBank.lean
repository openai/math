module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Ledger

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

open Multiplicative

def Spot.ballA (v : Spot K r) : Subgroup (Multiplicative v.F) :=
  if r = none then ⊥ else AddSubgroup.toSubgroup v.int.toAddSubgroup

def B.ballA (K : Type) [Field K] [NumberField K] (r : Row) :
    Subgroup (Multiplicative (B K r)) :=
  if r = none then ⊥ else AddSubgroup.toSubgroup (int K r).toAddSubgroup

abbrev Place.ballA (v : Place K) := v.spot.ballA

/- Local helpers for less expensive defeq in kernel replay. -/

private lemma group_compact {R : Type} [Ring R] [TopologicalSpace R] (s : Subring R)
    (h : IsCompact (s : Set R)) :
    IsCompact (AddSubgroup.toSubgroup s.toAddSubgroup : Set (Multiplicative R)) := h

private lemma group_open {R : Type} [Ring R] [TopologicalSpace R] (s : Subring R)
    (h : IsOpen (s : Set R)) :
    IsOpen (AddSubgroup.toSubgroup s.toAddSubgroup : Set (Multiplicative R)) := h

private lemma group_mem {R : Type} [Ring R] (s : Subring R) (x : R) :
    ofAdd x ∈ AddSubgroup.toSubgroup s.toAddSubgroup ↔ x ∈ s := Iff.rfl

namespace Spot

@[simp] lemma ballA_none (v : Spot K none) : v.ballA = ⊥ := by simp [ballA]

lemma ballA_some (v : Spot K (some p)) :
    v.ballA = AddSubgroup.toSubgroup v.int.toAddSubgroup := by simp [ballA]

lemma ballA_compact (v : Spot K r) : IsCompact (v.ballA : Set (Multiplicative v.F)) := by
  cases r
  · simp
  rw [ballA_some]; exact group_compact _ v.int_compact

lemma ballA_open (v : Spot K (some p)) : IsOpen (v.ballA : Set (Multiplicative v.F)) := by
  rw [ballA_some]; exact group_open _ v.int_open

end Spot

namespace B

@[simp] lemma ballA_none : ballA K none = ⊥ := by simp [ballA]
lemma ballA_some :
    ballA K (some p) = AddSubgroup.toSubgroup (int K (some p)).toAddSubgroup := by simp [ballA]

lemma ballA_compact : IsCompact (ballA K r : Set (Multiplicative (B K r))) := by
  cases r
  · simp
  rw [ballA_some]; exact group_compact _ int_compact

lemma ballA_open : IsOpen (ballA K (some p) : Set (Multiplicative (B K (some p)))) := by
  rw [ballA_some]; exact group_open _ int_open

abbrev spotA (K : Type) [Field K] [NumberField K] (r : Row) :
    Bank (Multiplicative (B K r)) (fun v : Spot K r => Multiplicative v.F) where
  get v := AddMonoidHom.toMultiplicative v.read.toAddMonoidHom
  send v := AddMonoidHom.toMultiplicative v.send.toAddMonoidHom
  std v := v.ballA
  compact_std := Spot.ballA_compact
  open_std := by simp
  get_send v x := v.read_send (toAdd x)
  get_send_of_ne h x := Spot.read_send_of_ne h (toAdd x)
  ext := (spotDisplay K r).extA
  fill := (spotDisplay K r).fillA (by simp)
  tendsto' := (spotDisplay K r).tendstoA (by simp)

lemma ballA_iff {x : B K r} :
    ofAdd x ∈ ballA K r ↔ ∀ v : Spot K r, ofAdd (v.read x) ∈ v.ballA := by
  cases r
  · simp only [ballA_none, Spot.ballA_none, Subgroup.mem_bot, ofAdd_eq_one]
    exact ⟨by rintro rfl; simp, fun h => ext_spot (by simp [h])⟩
  simp only [ballA_some, Spot.ballA_some, group_mem]; exact int_iff

lemma ballA_late : ∀ᶠ r in cofinite, ballA K r =
    AddSubgroup.toSubgroup (int K r).toAddSubgroup :=
  cofinite_row.mpr (Eventually.of_forall fun _ => ballA_some)

end B

lemma Place.ballA_late : ∀ᶠ v : Place K in cofinite, v.ballA =
    AddSubgroup.toSubgroup v.int.toAddSubgroup :=
  Place.cofinite_iff.mpr (cofinite_row.mpr (Eventually.of_forall fun _ v => v.ballA_some))

namespace Ade

variable (K)

abbrev rowA : Bank (Multiplicative (Ade K)) (fun r => Multiplicative (B K r)) where
  get r := AddMonoidHom.toMultiplicative (get r).toAddMonoidHom
  send r := AddMonoidHom.toMultiplicative (send r).toAddMonoidHom
  std := B.ballA K
  compact_std _ := B.ballA_compact
  open_std := cofinite_row.mpr (Eventually.of_forall fun _ => B.ballA_open)
  get_send _ x := send_apply (toAdd x)
  get_send_of_ne h x := send_apply_of_ne h (toAdd x)
  ext := (rowDisplay K).extA
  fill := (rowDisplay K).fillA B.ballA_late
  tendsto' := (rowDisplay K).tendstoA B.ballA_late

abbrev placeA : Bank (Multiplicative (Ade K)) (fun v : Place K => Multiplicative v.F) where
  get v := AddMonoidHom.toMultiplicative v.read.toAddMonoidHom
  send v := AddMonoidHom.toMultiplicative v.send.toAddMonoidHom
  std v := v.ballA
  compact_std v := v.spot.ballA_compact
  open_std := Place.cofinite_iff.mpr (cofinite_row.mpr
    (Eventually.of_forall fun _ v => v.ballA_open))
  get_send v x := v.read_send (toAdd x)
  get_send_of_ne h x := Place.read_send_of_ne h (toAdd x)
  ext := (placeDisplay K).extA
  fill := (placeDisplay K).fillA Place.ballA_late
  tendsto' := (placeDisplay K).tendstoA Place.ballA_late

end Ade
end OAI.NumberTheory.RankCircuits.LT
