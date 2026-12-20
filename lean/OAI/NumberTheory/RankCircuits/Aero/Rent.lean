module

public import OAI.NumberTheory.RankCircuits.Aero.Wire
public import OAI.NumberTheory.RankCircuits.Chip.Engine

/-! # Book rentals and split payments -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)

section
variable {X Y : Type}
lemma row_mem (A : Book X) : A.row ∈ A.pairs := Finset.mem_insert_self ..
lemma cozy (A : Book X) : Good A.row A.pairs :=
  Good.insert (fun p hp => Or.inl (A.strict p hp))

lemma cozy_more {A : Book X} {q : Pair X} (hl : q.score < A.row.score) :
    Good A.row (A.pairs ∪ {q}) := by
  simpa [Good,hl] using cozy A

lemma pairs_map (A : Book X) (f : X → Y) :
    (A.map f).pairs = A.pairs.image (Pair.map f) := by simp [Book.pairs,Book.map]

lemma fits_map {A B : Book X} (h : A.Fits B) (f : X → Y) : (A.map f).Fits (B.map f) := by
  rw [Book.Fits,pairs_map,pairs_map]
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r,hr,e⟩ := h p hp
  exact ⟨_,Finset.mem_image_of_mem _ hr,congrArg f e.1,e.2⟩

end

def heat := billPair (@id S.Site) i.t

def web (A : Book S.Site) := A.pairs.image (d.heat i)

lemma snug (A : Book S.Site) : insert (d.heat i A.row) (d.web i A) = d.web i A :=
  Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ (row_mem A))

variable {A B : Book S.Site} {q p : Pair S.Site}

lemma heat_fits (h : p.Fits q) : (d.heat i p).Fits (d.heat i q) :=
  ⟨h.1,div_le_div_of_nonneg_right h.2 (by positivity)⟩

lemma web_fits (h : A.Fits B) :
    ∀ p ∈ d.web i A, ∃ q ∈ d.web i B, Pair.Fits p q := by
  intro p hp
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q,hq,hf⟩ := h u hu
  exact ⟨_,Finset.mem_image_of_mem _ hq,d.heat_fits i hf⟩

def rent (A : Book S.Site) := thermal (d.price i) id i.t A.row A.pairs

def rentUp (A : Book S.Site) (q : Pair S.Site) :=
  thermal (d.price i) id i.t A.row (A.pairs ∪ {q})

def rise (A : Book S.Site) (q : Pair S.Site) := d.rentUp i A q - d.rent i A

lemma rent_eq (A : Book S.Site) :
    model (d.price i) (d.heat i A.row) (d.web i A) = d.rent i A :=
  (coe_thermal _ (cozy A) _ (Nat.cast_pos.mpr i.pos)).symm

lemma rentUp_eq (hl : q.score < A.row.score) :
    model (d.price i) (d.heat i A.row) (d.web i A ∪ {d.heat i q}) = d.rentUp i A q := by
  rw [rentUp,coe_thermal _ (cozy_more hl) _ (Nat.cast_pos.mpr i.pos),
    Finset.image_union, Finset.image_singleton]
  rfl

variable {V : Type} [CommRing V] [Algebra L V]

lemma rise_pay (hl : q.score < A.row.score) (x : V) :
    port (d.price i) (d.heat i q) x ≤
      bank (d.price i) (d.web i A) x + coin (d.rise i A q) := by
  simpa only [bank_singleton,snug,rise] using bank_increment (d.rent_eq i A) (d.rentUp_eq i hl) x

/-- Split with row consumed and dummy removed. -/
def fold (s : Split S.Site) (x : V) : Asset (d.market i) V :=
  mint _ (mask (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} x) +
    coin (-d.rentUp i s.B s.lo)

lemma fold_nonneg (s : Split S.Site) (x : V) : 0 ≤ d.fold i s x := by
  have h := via (mask_high (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} x)
  rw [model_coin _ _ (d.rentUp_eq i s.strict)] at h

  rw [fold,← coin_move,zero_add]
  exact h

private lemma refund {x y : EReal} {a b c : ℝ} (h : x + a ≤ y + b + c) :
    x ≤ y + ↑(c-a+b) := by
  simpa only [add_assoc, ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero,
    show b + (c + -a) = c-a+b by ring] using add_le_add_left h ((-a : ℝ) : EReal)

lemma fold_pay (s : Split S.Site) (hf : A.Fits s.B) (hl : s.lo.score < A.row.score) (x : V) :
    d.fold i s x ≤
      bank (d.price i) (d.web i A) x +
        coin (d.rise i A s.lo - d.rise i s.B s.lo) := by
  rw [fold,coin_move,neg_neg,add_assoc,← map_add,rise,rise,
    show ∀ a b c : ℝ, a - (b-c) + b = a + c by intros; ring]
  refine via_fee fun R => refund ?_
  have h := mask_bill_le (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo}
    R x (d.heat i A.row) (d.web i A) (by rw [snug,snug]; exact d.web_fits i hf)
  rwa [snug,rent_eq,rent_eq,d.rentUp_eq i hl] at h

variable {α : Type} {m : Sensor K α}

lemma heat_plus : d.heat i (plus S m) = front S i.t m := by
  simp [heat,billPair,plus,front,neg_div,mul_comm]

lemma heat_minus : d.heat i (minus S m) = rear S i.t m := by
  simp [heat,billPair,minus,rear,mul_comm]

lemma fold_sensor (hm : 0 < m.size) (x : V) :
    d.fold i (sensorSplit S hm) x =
      scope (d.price i) (front S i.t m) (rear S i.t m) x + coin (-d.trim i m) := by
  have h := d.rentUp_eq i (sensorSplit S hm).strict
  have ew : d.web i (sensorSplit S hm).B = insert (rear S i.t m) ∅ := by
    simp [sensorSplit,web,Book.pairs,Book.single,heat_minus]
  have er : d.heat i (sensorSplit S hm).B.row = rear S i.t m := d.heat_minus i
  have ef : d.heat i (sensorSplit S hm).lo = front S i.t m := d.heat_plus i
  rw [er,ew,ef,Finset.insert_union,model_insert,
    model_pulse _ (d.low i hm.le), EReal.coe_eq_coe_iff] at h
  rw [fold,← h,er,ew,ef,trim,scope_mask]
  congr 1
  exact same (row_bundle_fold ..)
