module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Account
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTape

/-!
# The bench board and complete input probes

The state reading both input masks with rear height R sees the pair
probe for the masks joined with those rears. The pair probe itself is
a fresh candidate on the bench board.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set
open Filter EN

variable {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom} {J : Job}

namespace Bench

variable (w : Bench O J)

def itemX : Item := ⟨_,Paid.leaf w.i J.anchor w.field⟩
def itemY : Item := ⟨_,Paid.leaf w.k J.drive w.field⟩

lemma item_ne : w.itemX ≠ w.itemY := by
  simp [itemX,itemY,w.apart]

def board : Board where
  items := {w.itemX,w.itemY}
  finite := finite_singleton _ |>.insert _
  closed := by
    rintro x (rfl|rfl)
    · rw [itemX]
      simp [Paid.parents]
    · rw [itemY]
      simp [Paid.parents]

lemma memX : w.itemX ∈ w.board.items := Or.inl rfl
lemma memY : w.itemY ∈ w.board.items := Or.inr rfl

abbrev tape : Tape w.board.slots :=
  { (Tape.single w.itemX.slot rfl).prod (Tape.single w.itemY.slot rfl)
    (by unfold Board.slots board; simp only [image_insert_eq,image_singleton,singleton_union])
    (disjoint_singleton.2 (fun h => w.item_ne (Item.injective_slot h))) with A := w.pair }

def draw : w.pair → Ω := w.tape.draw

def input : Ω → w.pair := fun o => (w.x o,w.y o)

set_option backward.isDefEq.respectTransparency.types false in
lemma draw_input : w.input ∘ w.draw = id := by
  funext v
  change (w.draw v w.itemX.slot,w.draw v w.itemY.slot) = v
  unfold draw tape
  rw [Tape.prod_draw_left _ _ _ _ _ _ (mem_singleton _),
    Tape.prod_draw_right _ _ _ _ _ _ (mem_singleton _),
    Tape.single_draw,Tape.single_draw]
  rfl

lemma result_input : w.result = w.port ∘ w.input := by
  funext o; rw [result,full,Pi.mul_apply,Pi.pow_apply]; rfl

lemma draw_result : w.result ∘ w.draw = w.port := by
  rw [w.result_input,Function.comp_assoc,w.draw_input]
  rfl

variable {b : Board}

lemma reads_x (hb : w.board ≤ b) : ReadsOnly b.slots w.x :=
  ReadsOnly.eval (Board.mem_slots.mpr (hb w.memX))

lemma reads_y (hb : w.board ≤ b) : ReadsOnly b.slots w.y :=
  ReadsOnly.eval (Board.mem_slots.mpr (hb w.memY))

lemma reads_input (hb : w.board ≤ b) : ReadsOnly b.slots w.input :=
  (w.reads_x hb).pair (w.reads_y hb)

lemma reads_result (hb : w.board ≤ b) : ReadsOnly b.slots w.result :=
  w.result_input ▸ (w.reads_input hb).map _

def rearX (R) := B.screen w.field J.anchorᶜ R
def rearY (R) := B.screen w.field J.driveᶜ R

lemma rear_itemX (R) : w.itemX.2.rear B R = [test (w.rearX R) w.x] := by
  unfold itemX; rw [Paid.rear,trim_eq J.anchor_sec.meas]; rfl

lemma rear_itemY (R) : w.itemY.2.rear B R = [test (w.rearY R) w.y] := by
  unfold itemY; rw [Paid.rear,trim_eq J.drive_sec.meas]; rfl

lemma base_eq (R δ) :
    base B w.board R δ = cap δ (w.rearX R) + cap δ (w.rearY R) := by
  classical
  have h : w.board.finite.toFinset = {w.itemX,w.itemY} := by ext; simp [board]
  rw [base,h,Finset.sum_insert (by simp [w.item_ne]),Finset.sum_singleton]
  simp [w.rear_itemX,w.rear_itemY,test]


def both (R : ℝ) (f g : Image) : Em B.geo w.pair :=
  (w.probe (w.wrap J.anchor R f)).pair (w.probe (w.wrap J.drive R g))

/-- Both readings, without the rear. -/
def SplitAsk (f g : Image) {X : L} (z : State B.geo X) (d : X → Ω) : Prop :=
  Sees (w.probe f) z (w.x ∘ d) ∧ Sees (w.probe g) z (w.y ∘ d)

variable {s : Set Angle} {R : ℝ} {f g : Image} {X : L} {z : State B.geo X} {d : X → Ω}

lemma volume_band : volume.real w.band = w.A.width := by
  rw [Measure.real,band,Real.volume_Icc,add_sub_cancel_left,
    ENNReal.toReal_ofReal w.A.width_pos.le]

lemma mask_rear (hR : 0 ≤ R) (hs : MeasurableSet s) :
    Mask (rect sᶜ w.band R) w.band :=
  mask_rect hs.compl measurableSet_Icc w.narrow hR

lemma mask_wrap (hR : 0 ≤ R) (hs : MeasurableSet s) (hf : Scoped J s f) :
    Mask (w.wrap s R f) w.band :=
  (w.mask hf).sup (w.mask_rear hR hs)

variable [O.OK]

lemma both_pos (hR : 0 ≤ R)
    (hf : Scoped J J.anchor f) (hg : Scoped J J.drive g) :
    Em.c B.geo _ 0 ≤ w.both R f g := by
  have gl := O.laws.glass_plain w.A
  rw [← Em.pair_c (A := w.field) (B := w.field)]
  exact Em.pair_mono
    (gl.nonneg (fit_mask (w.mask_wrap hR J.anchor_sec.meas hf) w.narrow))
    (gl.nonneg (fit_mask (w.mask_wrap hR J.drive_sec.meas hg) w.narrow))

variable [B.OK] [EmCore B.geo]

lemma probe_rear (hR : 0 ≤ R) (hs : MeasurableSet s) :
    w.probe (rect sᶜ w.band R) = B.screen w.field sᶜ R :=
  plain_rect O hs.compl measurableSet_Icc w.narrow w.volume_band hR

lemma probe_wrap (hR : 0 ≤ R) (hs : MeasurableSet s) (hf : Scoped J s f) :
    w.probe (w.wrap s R f) = w.probe f ⊔ B.screen w.field sᶜ R := by
  rw [← w.probe_rear hR hs]
  exact plain_sup O (w.mask hf) (w.mask_rear hR hs) w.narrow

lemma sees_both (hR : 0 ≤ R)
    (hf : Scoped J J.anchor f) (hg : Scoped J J.drive g) :
    Sees (w.both R f g) z (w.input ∘ d) ↔
      w.SplitAsk f g z d ∧
      Sees (w.rearX R) z (w.x ∘ d) ∧ Sees (w.rearY R) z (w.y ∘ d) := by
  rw [both,w.probe_wrap hR J.anchor_sec.meas hf,w.probe_wrap hR J.drive_sec.meas hg]
  rw [Sees,Em.emit_pair_iff,Em.emit_sup,Em.emit_sup]
  exact and_and_and_comm

lemma both_ready_iff (hb : w.board ≤ b)
    (hf : Scoped J J.anchor f) (hg : Scoped J J.drive g)
    (hr : Ready B b R z d) :
    Sees (w.both R f g) z (w.input ∘ d) ↔ w.SplitAsk f g z d := by
  rw [w.sees_both hr.nonneg hf hg]
  apply and_iff_left
  exact ⟨hr.actual (test (w.rearX R) w.x)
    ⟨_,hb w.memX,by rw [w.rear_itemX]; exact List.mem_singleton.mpr rfl⟩,
    hr.actual (test (w.rearY R) w.y)
    ⟨_,hb w.memY,by rw [w.rear_itemY]; exact List.mem_singleton.mpr rfl⟩⟩

lemma both_ready [TapAPI B] (hR : 0 ≤ R)
    (hf : Scoped J J.anchor f) (hg : Scoped J J.drive g) :
    Ready B w.board R (w.both R f g).state w.draw := by
  have self := Sees.self (w.both R f g)
  have low := self.mono (w.both_pos hR hf hg)
  refine ⟨hR,?_,?_⟩
  · intro A h
    rw [← B.shade_const] at low
    have h0 := TapAPI.sees_tap (IsTap.const _) low A h
    rw [Bank.shade_const] at h0
    exact h0
  · rw [← w.draw_input] at self
    obtain ⟨hx,hy⟩ := ((w.sees_both hR hf hg).mp self).2
    rintro t ⟨i,(rfl|rfl),ht⟩
    · rw [w.rear_itemX,List.mem_singleton] at ht
      exact ht ▸ hx
    · rw [w.rear_itemY,List.mem_singleton] at ht
      exact ht ▸ hy

end Bench
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
