module

public import OAI.NumberTheory.Langlands.Rack.Panel.CellPanel
public import OAI.NumberTheory.Langlands.Rack.SignedOps

/-!
# Positive and negative families in cells

On cells admitting coordinates directly, these amount in row coordinates to the
ordinary `Signed`. Applies also to rank zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac NNReal
open LForm

universe u v
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}

namespace Rack

variable [FBComplement C] [LMS.CompletionTheory.{u}]
  {Ω : Type v} {J : JensenTest Ω} {p : Panel J (FB.system C)} {i : Side}
  {x : Ω → Cell L} {y : Ω → Cell M}
  {u : Ω → FB.system C A} {v : Ω → FB.system C B}

variable {g : Gens (FB.system C) Ω} {x' : Ω → Cell L}

/-- Semantic signed expressions. -/
def CellSigned (J : JensenTest Ω) (g : Gens (FB.system C) Ω) (i : Side) (x : Ω → Cell L) : Prop :=
  ∀ p : Panel J (FB.system C), g ≤ p.m → p.CellFace i x

/-- Signed both ways. -/
def CellMark (J : JensenTest Ω) (g : Gens (FB.system C) Ω) (x : Ω → Cell L) : Prop :=
  ∀ i, CellSigned J g i x

lemma cellSigned_coord (a : L.Coord A) :
    CellSigned J g i x ↔ Signed J (FB.system C) g i (fun t => a.place.symm (x t)) :=
  ⟨fun hx => signed_of_face fun p h => (Panel.cellFace_iff a).mp (hx p h),
    fun hx p h => (Panel.cellFace_iff a).mpr (hx.face p h)⟩

lemma cellSigned_of_coord [Subsingleton (Eval C)]
    (h : ∀ {A} (a : L.Coord A), Signed J (FB.system C) g i (fun t => a.place.symm (x t))) :
    CellSigned J g i x := by
  by_cases thin : 0 < len (FG C) P
  · obtain ⟨_, ⟨a⟩⟩ := L.exists_coord thin
    exact (cellSigned_coord a).mpr (h a)
  · exact fun _ _ => Panel.cellFace_thin thin

lemma cellSigned_asCell :
    CellSigned J g i (fun t => A.asCell (u t)) ↔ Signed J (FB.system C) g i u :=
  ⟨fun hx => signed_of_face fun p h => Panel.cellFace_asCell.mp (hx p h),
    fun hx p h => Panel.cellFace_asCell.mpr (hx.face p h)⟩

lemma Signed.asCell (hu : Signed J (FB.system C) g i u) :
    CellSigned J g i (fun t => A.asCell (u t)) :=
  cellSigned_asCell.mpr hu

lemma Mark.asCell (hu : Mark J (FB.system C) g u) :
    CellMark J g (fun t => A.asCell (u t)) :=
  fun i => (hu.signed i).asCell

namespace CellSigned

open Geometry.Langlands

lemma coord (hx : CellSigned J g i x) (a : L.Coord A) :
    Signed J (FB.system C) g i (fun t => a.place.symm (x t)) := (cellSigned_coord a).mp hx

lemma const (c : Cell L) : CellSigned J g i (fun _ => c) :=
  fun _ _ => .const _

lemma snd (h : CellSigned J g i (fun t => Cell.sum (x t) (y t))) : CellSigned J g i y :=
  fun p hp => (h p hp).snd

lemma sum (hx : CellSigned J g i x) (hy : CellSigned J g i y) :
    CellSigned J g i (fun t => Cell.sum (x t) (y t)) :=
  fun p h => (hx p h).sum (hy p h)

lemma slot (hx : CellSigned J g i x) (M : LForm Q) :
    CellSigned J g i (fun t => Cell.sum (0 : Cell M) (x t)) := (const _).sum hx

lemma shift (hx : CellSigned J g i x) {f} (hf : f ∈ J.h) :
    CellSigned J g i (fun t => BT.shift (x t) (f t)) := by
  obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
  apply snd (x := fun t => BT.shift (0 : Cell M) (f t))
  apply (cellSigned_coord a).mpr
  convert ((hx.slot M).coord a).shift hf using 1
  exact funext fun t => a.place.injective (by simp [Cell.sum_shift, a.place_shift])

lemma tensor (hx : CellSigned J g i x) (hy : CellSigned J g i y) :
    CellSigned J g i (fun t => Cell.tensor (x t) (y t)) :=
  fun p h => (hx p h).tensor (hy p h)

lemma move (hx : CellSigned J g i x) (e : IsoA P Q)
    (k : ∀ t, CForm.reframe e (x t).val = (y t).val) : CellSigned J g i y :=
  fun p h => (hx p h).move e k

lemma reframe (hx : CellSigned J g i x) (e : IsoA P Q) :
    CellSigned J g i (fun t => Cell.reframe e (x t)) :=
  hx.move e (fun _ => rfl)

lemma rebase (hx : CellSigned J g i x) {N : LForm P} (s : EBT.Same (Finish.mk L) (Finish.mk N)) :
    CellSigned J g i (fun t => EBT.Cell.rebase s (x t)) :=
  hx.move (.refl P) (fun _ => CForm.reframe_refl _)

lemma project (hx : CellSigned J g .pos x) {f : Mor P Q} (hf : f.Epic) :
    CellSigned J g .pos (fun t => Cell.project hf (x t)) :=
  fun p h => (hx p h).project hf

lemma restrict (hx : CellSigned J g .neg x) {f : Mor Q P} (hf : f.Monic) :
    CellSigned J g .neg (fun t => Cell.restrict hf (x t)) :=
  fun p h => (hx p h).restrict hf

lemma sup (hx : CellSigned J g .pos x) (hx' : CellSigned J g .pos x') :
    CellSigned J g .pos (fun t => x t ⊔ x' t) := by
  obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
  apply snd (x := fun _ => (0 : Cell M))
  apply (cellSigned_coord a).mpr
  simpa [Cell.slot_sup] using ((hx.slot M).coord a).sup ((hx'.slot M).coord a)

lemma inf (hx : CellSigned J g .neg x) (hx' : CellSigned J g .neg x') :
    CellSigned J g .neg (fun t => x t ⊓ x' t) := by
  obtain ⟨_, M, _, ⟨a⟩⟩ := L.slot
  apply snd (x := fun _ => (0 : Cell M))
  apply (cellSigned_coord a).mpr
  simpa [Cell.slot_inf] using ((hx.slot M).coord a).inf ((hx'.slot M).coord a)

variable [NatTransferWorks.{u,v}]

lemma bounded (hx : CellSigned J g i x) (hg : Joint J (FB.system C) g) : HasBound x :=
  hg.panel.elim fun p h => (hx p h).run.bounded

lemma rank_le (hx : CellSigned J g .pos x) (hg : Joint J (FB.system C) g) :
    rk (x J.center) ≤ J.source (fun t => rk (x t)) := by
  obtain ⟨p,h⟩ := hg.panel
  rw [← (p.T.cell L).rank (hx.bounded hg)]
  exact rk_mono (hx p h).run.le

lemma le_rank (hx : CellSigned J g .neg x) (hg : Joint J (FB.system C) g) :
    J.source (fun t => rk (x t)) ≤ rk (x J.center) := by
  obtain ⟨p,h⟩ := hg.panel
  rw [← (p.T.cell L).rank (hx.bounded hg)]
  exact rk_mono (hx p h).run.le

lemma gap (hx : CellSigned J g .pos x) (hx' : CellSigned J g .neg x')
    (hg : Joint J (FB.system C) g) :
    gap (x J.center) (x' J.center) ≤ J.source (fun t => gap (x t) (x' t)) := by
  obtain ⟨p,h⟩ := hg.panel
  exact (gap_mono_left (hx p h).run.le _).trans
    ((gap_anti_right (hx' p h).run.le _).trans
      ((p.T.cell L).gap_le (hx.bounded hg) (hx'.bounded hg)))

end CellSigned

lemma cellMark_of_coord [Subsingleton (Eval C)]
    (h : ∀ {A} (a : L.Coord A), Mark J (FB.system C) g (fun t => a.place.symm (x t))) :
    CellMark J g x :=
  fun i => cellSigned_of_coord fun a => (h a).signed i

lemma CellMark.signed (hx : CellMark J g x) (i) : CellSigned J g i x := hx i

lemma cellSigned_of_approx (bx : HasBound x)
    (h : ∀ ε > 0, ∃ w, CellSigned J g i w ∧
      i.gap (x J.center) (w J.center) + J.source (fun t => i.gap (w t) (x t)) ≤ ε) :
    CellSigned J g i x := by
  obtain ⟨_, M, A, ⟨a⟩⟩ := L.slot
  apply CellSigned.snd (x := fun _ => (0 : Cell M))
  apply (cellSigned_coord a).mpr
  refine signed_of_approx ((bx.afterLip (Cell.iso_slot _).lipschitzWith).afterLip a.lip_symm_place) ?_
  intro ε hε
  obtain ⟨w, hw, hi⟩ := h _ (mul_pos A.dim_pos hε)
  refine ⟨_, (hw.slot M).coord a, ?_⟩
  have sc (x y : Cell L) :
      A.dim * i.gap (a.place.symm (Cell.sum 0 x)) (a.place.symm (Cell.sum 0 y)) = i.gap x y := by
    cases i <;> simp [← a.gap_place, Cell.gap_sum]
  rw [← mul_le_mul_iff_right₀ A.dim_pos, mul_add, ← Mean.const_mul]
  simpa only [sc] using hi

variable [NatTransferWorks.{u,v}]

lemma cellMark_coord (a : L.Coord A) :
    CellMark J g x ↔ Mark J (FB.system C) g (fun t => a.place.symm (x t)) :=
  ⟨fun hx => mark_of_signed ((hx _).coord a) ((hx _).coord a),
    fun hx i => (cellSigned_coord a).mpr (hx.signed i)⟩

lemma CellMark.coord (hx : CellMark J g x) (a : L.Coord A) :
    Mark J (FB.system C) g (fun t => a.place.symm (x t)) :=
  (cellMark_coord a).mp hx

lemma cellMark_asCell :
    CellMark J g (fun t => A.asCell (u t)) ↔ Mark J (FB.system C) g u :=
  ⟨fun hx => mark_of_signed (cellSigned_asCell.mp (hx _)) (cellSigned_asCell.mp (hx _)),
    fun hx => hx.asCell⟩

lemma CellSigned.mark (hx : CellSigned J g i x)
    (hr : J.source (fun t => rk (x t)) = rk (x J.center)) :
    CellMark J g x := by
  obtain ⟨_, M, A, ⟨a⟩⟩ := L.slot
  suffices h : CellMark J g (fun t => Cell.sum (0 : Cell M) (x t)) from fun i => (h i).snd
  apply (cellMark_coord a).mpr
  apply ((hx.slot M).coord a).mark
  rw [← mul_right_inj' A.dim_ne_zero, ← Mean.const_mul]
  simpa only [← a.rk_place, OrderIso.apply_symm_apply, Cell.rk_slot] using hr

end Rack
end OAI.NumberTheory.Langlands
