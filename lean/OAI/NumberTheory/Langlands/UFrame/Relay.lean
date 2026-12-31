module

public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Relay along variable scales

Adapted from `RankedRelay`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter
open scoped Ac

variable {I : Type} (U : UFrame I)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {D : I → Ac.{0}} [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  (F : ∀ i, AF (C i) (D i)) {r : ℝ}

def Relayable (r : ℝ) : Prop :=
  ∃ t, Tendsto t U.f (nhds r) ∧ ∀ᶠ i in U.f, (F i).Scales (t i)

local notation "P" => U.ranked C
local notation "Q" => U.ranked D

namespace Relayable
variable {U F} (h : U.Relayable F r)

include h in
lemma ok (X) (hx : (P).ok X) : (Q).ok (fun i ↦ F i (X i)) := by
  obtain ⟨t, ht, hf⟩ := h
  rw [ranked_ok] at *
  obtain ⟨b, hb⟩ := hx
  refine ⟨(r+1)*b, ?_⟩
  filter_upwards [hb, hf, ht.eventually (gt_mem_nhds (lt_add_one r))] with i l f a
  rw [f.len_mul]
  exact mul_le_mul_of_nonneg a.le l f.nonneg (((len _).nonneg _).trans l)

variable [Serre.Available.{0}]

abbrev raw := ((Q).into (fun i ↦ ((P).eval i).seq (F i)) (fun X ↦
  h.ok _ ((P).ok_eval X)))

lemma exact : h.raw.Exact := by
  refine (Q).into_exact _ _ ?_
  obtain ⟨t, ht, hf⟩ := h
  filter_upwards [hf] with i f
  exact ((P).eval_exact i).seq f.exact

lemma length (X : (P).Seq) : len _ (h.raw X) = r * len _ ((P).q X) := by
  refine tendsto_nhds_unique (U.ranked_transfers D _) ?_
  obtain ⟨t, ht, hf⟩ := (show U.Relayable F r from h)
  apply (ht.mul (U.ranked_transfers C ((P).q X))).congr'
  filter_upwards [hf] with i f
  exact (f.len_mul _).symm

lemma inverts : h.raw.Inverts (P).negligible.Weak :=
  Serre.inverts h.exact fun X k => by
    apply len_faithful
    rw [h.length]
    change _ * ENNReal.toReal ((P).seqLength X) = _
    rw [((P).negligible_null X).mp k, ENNReal.toReal_zero, mul_zero]

@[instance_reducible]
def relay : AF (P).cat (Q).cat :=
  (P).desc h.raw h.inverts

lemma map (X Y) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    h.relay.map ((P).map X Y f) =
      (Q).map (h.relay X) (h.relay Y) (fun i ↦ (F i).map (f i)) :=
  (P).desc_map h.raw h.inverts X Y f

lemma scales : h.relay.Scales r where
  exact := (P).desc_exact _ h.inverts h.exact
  len_mul X := h.length ((P).repr X)
  nonneg := by
    obtain ⟨t, ht, hf⟩ := h
    exact ge_of_tendsto ht (hf.mono fun i f => f.nonneg)

-- Compatible with UFrame.relay by definitional equality.

end Relayable

end OAI.NumberTheory.Langlands.UFrame
