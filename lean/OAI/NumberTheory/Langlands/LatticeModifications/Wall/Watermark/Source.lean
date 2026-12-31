module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Trickle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Shade
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Source
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside

/-!
Assembly of the shallow well API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Watermark

open ArithmeticGeometry.Langlands
open Ordnance

def Rate.aperture (w : Rate S) : Aperture S := ⟨w.val,w.pos⟩
def Rate.press (w : Rate S) (A : Ordnance S) : A.Birch :=
  ⟨fun X => Printed w X⟩

lemma Printed.slice {w : Rate S} {X : A.Rig} {d b} (h : Printed w X d b) :
    ∃ g, Sprinkler b g X d := by
  obtain ⟨z,rfl,u,p⟩ := h.1
  exact ⟨z.p.b,rfl,(u _ le_rfl).1.orchard,p.support,
    fun _ hi _ _ ht hc => Die.dry (z := z) p hc hi ht,
    fun _ hi _ _ ht hc _ => Die.wet (z := z) p hc hi ht⟩

def Trickle.fount {b : Badge S R.home} {l} (t : Trickle b l) : Fount b l :=
  ⟨t.space,t.map,t.i,t.rate⟩

lemma Trickle.valid {b : Badge S R.home} {l} (t : Trickle b l) : t.fount.Valid := by
  refine ⟨t.charted,t.fg,t.pos,?_,?_⟩
  · rw [Layer.generic_eq _ 0,compl_compl]; exact t.off
  · rw [Layer.generic_eq _ 0,compl_compl]; exact t.through

lemma lights (A : Ordnance S) (tune : A.Tuned) :
    ∃ (F : FieldOver R.toGround) (C : Scene S F), ∃ t, A.Active C t := by
  obtain ⟨F⟩ := tune.field
  obtain ⟨q,hq⟩ := tune.note
  have pos := norm_pos_iff.mpr (F.scale_ne_zero q)
  have d : -Real.log ‖F.scale q‖ = A.depth := by
    rw [F.norm_scale,log_pRad,neg_mul,neg_neg,hq]
  have small : ‖F.scale q‖ < 1 :=
    (Real.log_neg_iff pos).mp (neg_pos.mp (d.symm ▸ A.positive))
  let t : unitBall F.K := ⟨_,small.le⟩
  have u (i) : ‖A.T.offset A.N t 0 i‖ < 1 := by
    obtain ⟨z,hz⟩ := A.T.offset_dvd_watermark A.N t 0 i
    rw [hz]
    exact lt_of_le_of_lt ((norm_mul_le ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) z.property)) small
  exact ⟨F,_,t,norm_pos_iff.mp pos,small,d,0,Scene.at_standard _ u⟩

variable [BuildAPI R] [AxleLaw S] [PlumbAxleLaw S] [ScreenAPI R] [ArmAPI R]
    [AnchorAPI R.k] [PlateauAPI R] [S.CanopyAPI] [Axle.ShadeLaw S]

theorem supplies (k : Keys S) (sp : Springboard S) (tall : Tall S)
    (leaf : ∀ᶠ l in atTop, ∀ b : Badge S R.home, b.Leafy l)
    (re : Store.Reusable S) (w : Rate S) (B : Ordnance S) (hB : B.Tuned) :
    ∃ W : Founts S, W.Valid ∧ ∀ (A : Ordnance S), A.Tuned → A.Epoch →
      ∃ p : A.Birch, p.Source w.aperture W := by
  obtain ⟨_,_,_,on⟩ := lights B hB
  have create (b : Badge S R.home) (l : ℕ) (pos : 0 < l)
      (o : Orchard (fun _ : Unit => b) l) : ∃ t : Trickle b l, Streams t :=
    streams k on sp tall re
      (Axle.ShadeLaw.often.mono fun _ g c => g b c.data)
      (Badge.Leafy.settled ⟨pos,o.gaze ()⟩)
  choose t ht using create
  let W : Founts S := ⟨fun b l p o => (t b l p o).fount⟩
  refine ⟨W,fun b l p o => (t b l p o).valid,?_⟩
  intro A tune ep
  have q : Flow A := ⟨k,ep.armed,lights A tune⟩
  obtain ⟨_,_,_,act⟩ := q.lights
  have issue {b : Basin A.D S} := printed k tall leaf (wakes act) w ep.armed (depth_rat act)
    (b := b)
  refine ⟨w.press A, {
    issues := issue
    valid := Printed.valid
    mild := Printed.mild
    pull := fun h _ g => Printed.pull h ep.armed g
    eff := Printed.eff
    range := q.bounds
    localizes := q.apart
    read := fun h _ _ _ a => Printed.read h k a
    aperture := fun h _ same n p => q.zone h.tells h.different same n p
    mirrors := ?_
    slice := Printed.slice
    stream := ?_ }⟩
  · intro X good c z g v
    exact q.reflects_many (fun r => r.told) c z g v
  · intro b l p o
    obtain ⟨v,m⟩ := valid_wide act b.coast
    filter_upwards [issue v m,ht b l p o q]
    rintro X ⟨d,h⟩ test
    obtain ⟨high,e⟩ := test h
    refine ⟨d,h,high,fun y => ?_⟩
    obtain ⟨x,e₁,e₂⟩ := e y
    exact ⟨x,e₁,e₂.le⟩

theorem source (k : Keys S) (sp : Springboard S) (tall : Tall S)
    (leaf : ∀ᶠ l in atTop, ∀ b : Badge S R.home, b.Leafy l)
    (re : Store.Reusable S) : SourceAPI S where
  supply := by
    rintro ⟨B,hB⟩
    have : PumpAPI S := pump k sp tall re
    obtain ⟨w⟩ := rate (S := S)
    exact ⟨w.aperture,supplies k sp tall leaf re w B hB⟩

end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
