module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Gate
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Auction from gated chunks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Insertion

variable {X J C A I Node : Type*} [Fintype A]

/-- Extra capped measurement, to recover the common bias on chamber sites. -/
def Speech.pad (s : Speech A I) (P : Dialect J C A I) :=
  min (P.offset + P.σ * P.bias s.z none) (min (s.gate P) s.cap)

/-- Upper bound for total offer with padding. -/
def Dialect.peak [Fintype J] (P : Dialect J C A I) (credit weight : ℝ) :=
  P.offset * P.d + credit + weight * (2*P.unit) + Fintype.card J * (2*P.unit)

/-- Upper bound on the reservation. -/
def Dialect.bank (P : Dialect J C A I) :=
  (P.offset + 10 * P.unit) * P.d

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] {P : Dialect J C A I}

namespace Speech
variable {s : Speech A I} (f : P.Fit)
include f

omit [LinearOrder J] [LinearOrder C] in
lemma Spot.pad (h : s.Spot P) :
    s.pad P = P.offset + P.σ * P.bias s.z none :=
  min_eq_left ((add_le_add le_rfl <| ((h.slot f).2 none).trans <|
      by linarith only [f.κ,f.size]).trans (h.slot f).1)

variable [Nonempty C]

lemma bank (k : Knot J C P.d) :
    (s.tip P k).apex ≤ P.bank := by
  have : (s.tip P k).apex ≤ ∑ _t ∈ k.keep, (P.offset + 10 * P.unit) := by
    refine Finset.sum_le_sum fun _ _ =>
      (min_le_right ..).trans ((min_le_left ..).trans ?_)
    rw [gate,Simplex.gate,Dialect.unit, mul_comm 10, mul_assoc]
    gcongr
    · exact f.small_.sigma.le
    · exact P.pos.le
    · linarith only [Simplex.soon_nonpos s.z]
  simpa only [Dialect.bank, Finset.sum_const,k.card_keep f.enough,nsmul_eq_mul,
    mul_comm (_+_)] using this

end Speech

/-- Local speeches for auction sites, with credit and padding weight. -/
structure Talk (X : Type*) (P : Dialect J C A I) where
  s : X → Speech A I
  E : Set X
  credit : ℝ
  weight : ℝ

namespace Talk

variable [Nonempty C] (T : Talk X P)

def ledger : Ledger X J C P.d where
  E := T.E
  κ := P.κ
  τ := P.τ
  pedestal _ := P.offset * P.d
  markup x := T.credit + T.weight * ((T.s x).pad P - P.offset)
  tip k x := (T.s x).tip P k
  grid x := (T.s x).grid P


structure On (x : X) : Prop where
  regular : ((T.s x).grid P).Regular P.d P.τ
  spot : (T.s x).Spot P
  chunk (t) : (T.s x).chunk P t = (T.s x).raw P t ∧ ((T.s x).grid P).bid t ≤ 2*P.unit

variable {T}

lemma on [LinearOrder I] [Fintype I] [Nonempty J] [Nonempty I]
    {F : Forest I Node} {K : ℝ} {ready : Node → I → Prop}
    {x : X} (f : P.Fit) (hx : x ∈ T.ledger.hall)
    (test : P.Test F K (T.s x).x ready)
    (well : P.Hit (P.bias (T.s x).z) (T.s x).x →
      P.offset + 3*P.unit ≤ (T.s x).cap) :
    T.On x := by
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
  have spot := (Speech.discount_forces f hk.2 test well).2.2
  exact ⟨test.regular _,spot,spot.inactive f test⟩

variable [TopologicalSpace X]

structure Nice (T : Talk X P) : Prop where
  fit : P.Fit
  weight : 0 ≤ T.weight
  isOpen : IsOpen T.E
  lit : ∀ x ∈ T.ledger.hall, T.On x
  pad : ContinuousOn (fun x => (T.s x).pad P) T.E
  chunk (t) : ContinuousOn (fun x => (T.s x).chunk P t) T.E
  deep (k) : ContinuousOn (fun x => ((T.s x).tip P k).deep) T.E

namespace Nice
variable (h : T.Nice)
include h

lemma good : T.ledger.Good where
  pos := h.fit.κ
  dim := h.fit.dim
  small := h.fit.room
  tip _ x _ := (T.s x).tip_good h.fit _
  regular _ hx := (h.lit _ hx).regular
  detect _ _ hx := (Speech.discounted h.fit hx.2).1
  apex k x hx := by
    change ∑ t ∈ k.keep, (T.s x).chunk P t = P.offset * P.d + _
    simp_rw [fun t => ((h.lit x hx).chunk t).1, Speech.raw]
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,k.card_keep h.fit.enough,mul_comm]
    rfl

lemma markup {x} (hx : x ∈ T.ledger.hall) :
    T.ledger.markup x = T.credit + T.weight * (P.σ * P.bias (T.s x).z none) := by
  simp only [ledger,(h.lit x hx).spot.pad h.fit,add_sub_cancel_left]

lemma top {x} (hx : x ∈ T.ledger.hall) :
    T.ledger.top x ≤ P.peak T.credit T.weight := by
  rw [Ledger.top,h.markup hx,Dialect.peak, add_assoc (_ * _) T.credit]
  refine add_le_add (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (((h.lit x hx).spot.slot h.fit).2 _) h.weight))) ?_
  exact (Finset.sum_le_sum fun t _ => ((h.lit x hx).chunk t).2).trans_eq (by simp)

lemma region (k) : IsOpen (T.ledger.region k) := by
  let g x := (T.ledger.tip k x).apex - (T.ledger.tip k x).deep
  have c : ContinuousOn g T.E :=
    (continuousOn_finsetSum _ (fun t _ => h.chunk t)).sub (h.deep k)
  have eq : T.ledger.region k = T.E ∩ g ⁻¹' (Set.Ioi 0) := by
    ext x
    dsimp [Ledger.region,g]
    rw [Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioi,sub_pos]
    apply and_congr_right
    intro hx
    refine ⟨?_, fun he fl => he.ne fl.2.symm⟩
    intro nf
    have good := h.good.tip k _ hx
    by_cases s : (T.ledger.tip k x).apex = (T.ledger.tip k x).shallow
    · exact lt_of_le_of_ne good.deep_le (fun e => nf ⟨s,e.symm⟩)
    · exact sub_pos.mp (h.good.pos.trans_le
        (good.safety (lt_of_le_of_ne good.shallow_le (Ne.symm s))))
  rw [eq]
  exact c.isOpen_inter_preimage h.isOpen isOpen_Ioi

lemma soft : Soft T.ledger.hall T.ledger.top := by
  have cont : ContinuousOn T.ledger.top T.ledger.hall := by
    have hall : T.ledger.hall ⊆ T.E := T.ledger.hall_subset
    have m : ContinuousOn T.ledger.markup T.E :=
      continuousOn_const.add
        (continuousOn_const.mul (h.pad.sub continuousOn_const))

    refine (continuousOn_const.add (m.mono hall)).add
      (continuousOn_finsetSum _ fun t _ => ?_)
    have c : ContinuousOn (fun x => (T.s x).chunk P t - P.offset) T.ledger.hall :=
      ((h.chunk _).mono hall).sub continuousOn_const
    exact c.congr fun x hx => (sub_eq_iff_eq_add'.mpr ((h.lit x hx).chunk t).1).symm
  exact ⟨⟨_,fun _ hx => h.top hx⟩, fun _ _ =>
    cont.isOpen_inter_preimage (isOpen_iUnion h.region) isOpen_Ioi⟩
end Nice
end Talk
end OAI.NumberTheory.Langlands.LatticeModifications.Link
