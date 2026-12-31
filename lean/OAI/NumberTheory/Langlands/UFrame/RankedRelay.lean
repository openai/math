module

public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-! Common-scale maps between ranked ultraproducts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter
open scoped Ac

universe u v w

variable {I : Type u} (U : UFrame I)
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {D : I → Ac.{w}} [∀ i, Abel (D i)] [∀ i, Measured (D i)]

local notation "P" => U.ranked C
local notation "Q" => U.ranked D

variable (F : ∀ i, AF (C i) (D i)) {r : ℝ} (h : ∀ i, (F i).Scales r)

include h in
lemma relay_ok (X) (hx : (P).ok X) : (Q).ok (fun i ↦ F i (X i)) := by
  rw [ranked_ok] at *
  obtain ⟨b, hb⟩ := hx
  refine ⟨r*b, ?_⟩
  filter_upwards [hb] with i l
  exact ((h i).len_mul _).trans_le (mul_le_mul_of_nonneg_left l (h i).nonneg)

variable [Serre.Available.{max u w}]

abbrev relayG := ((Q).into (fun i ↦ ((P).eval i).seq (F i)) (fun X ↦
  U.relay_ok F h _ ((P).ok_eval X)))

local notation "G" => U.relayG F h

lemma relayG_exact : (G).Exact :=
  (Q).into_exact _ _ (.of_forall fun i ↦ ((P).eval_exact i).seq (h i).exact)

variable [Serre.Available.{max u v}]

lemma relayG_len (X : (P).Seq) : len _ (G X) = r * len _ ((P).q X) :=
  tendsto_nhds_unique (U.ranked_transfers D _) <|
    ((U.ranked_transfers C ((P).q X)).const_mul r).congr (fun i ↦ ((h i).len_mul _).symm)

lemma relayG_inverts : (G).Inverts (P).negligible.Weak :=
  Serre.inverts (U.relayG_exact F h) fun X k => by
    apply len_faithful
    rw [U.relayG_len F h]
    change _ * ENNReal.toReal ((P).seqLength X) = _
    rw [((P).negligible_null X).mp k, ENNReal.toReal_zero, mul_zero]

@[instance_reducible]
def relay : AF (P).cat (Q).cat :=
  (P).desc G (U.relayG_inverts F h)

lemma relay_rep (X : (P).cat) (i : I) : (U.relay F h X).rep i = F i (X.rep i) := rfl

lemma relay_map (X Y) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (U.relay F h).map ((P).map X Y f) =
      (Q).map (U.relay F h X) (U.relay F h Y) (fun i ↦ (F i).map (f i)) :=
  (P).desc_map G (U.relayG_inverts F h) X Y f

lemma relay_scales : (U.relay F h).Scales r where
  exact := (P).desc_exact _ (U.relayG_inverts F h) (U.relayG_exact F h)
  len_mul X := U.relayG_len F h ((P).repr X)
  nonneg := by
    obtain ⟨i, _⟩ := (eventually_true (f := U.f)).exists
    exact (h i).nonneg


universe z
variable {E : I → Ac.{z}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]
  [Serre.Available.{max u z}]

lemma relay_seq {s t : ℝ} (H : ∀ i, AF (D i) (E i)) (k : ∀ i, (H i).Scales s)
    (l : ∀ i, ((F i).seq (H i)).Scales t) :
    (U.relay F h).seq (U.relay H k) = U.relay (fun i ↦ (F i).seq (H i)) l := by
  refine (P).fun_ext (fun _ ↦ rfl) ?_
  intro X Y f
  rw [AF.seq_map, relay_map, relay_map, relay_map]
  rfl

omit [Serre.Available.{max u w}] [Serre.Available.{max u z}] in
lemma relay_id (k : ∀ i, (AF.id (C i)).Scales r) :
    U.relay (fun i ↦ AF.id (C i)) k = AF.id (P).cat := by
  refine (P).fun_ext (fun _ ↦ rfl) ?_
  intro X Y f
  rw [relay_map]
  rfl

end OAI.NumberTheory.Langlands.UFrame
