/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rocket.Radio
public import OAI.NumberTheory.RankCircuits.Rocket.Track
public import OAI.NumberTheory.RankCircuits.Backpost.Nearest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Harp Dynamo
set_option synthInstance.maxSize 4096
variable (z : Archive)


theorem regular_into : Arena.Embeds.Regular z.into :=
  ⟨z.legal_into,fun _ _ h => h⟩

/-- Project High to the image of Sharp. -/
def radar (y : z.High.Pt) : z.High.Pt :=
  z.into (z.embeds_into.nearest z.regular_into y)

lemma radar_forward (x) : z.radar (z.forward x) = z.forward x := by
  rw [radar,forward_eq,z.embeds_into.nearest_embed]

lemma lift_radar (y : z.High.Pt) :
    ∃ x, x.Fits gS ∧ z.forward x = z.radar y := by
  obtain ⟨x,p,e⟩ := z.Zg.drop_onto (h := topS) (by trop)
    (z.embeds_into.nearest z.regular_into y)
  exact ⟨x,p,congrArg z.into e⟩

lemma radar_d (x y) : (z.radar x).d (z.radar y) ≤ x.d y := by
  unfold radar; rw [z.embeds_into.d]
  exact z.embeds_into.nearest_d ..

lemma radar_tail (x y a) : (z.radar x).tail (z.radar y) a ≤ x.tail y a := by
  unfold radar; rw [z.embeds_into.tail]
  exact z.embeds_into.nearest_tail ..

lemma radar_owe (x y a) : (z.radar x).owe (z.radar y) a ≤ x.owe y a := by
  unfold radar; rw [z.embeds_into.owe]
  exact z.embeds_into.nearest_owe ..


lemma radar_atop [z.Ukulele] {A} (m : z.InBudget A) (h : NF.Full A) (x) :
    z.radar (z.atop A x) = z.atop A (z.radar x) := by
  unfold radar
  rw [z.embeds_into.nearest_map z.regular_into _ _ (z.into_beneath m h), z.into_beneath m h]

lemma radar_note [z.Ukulele] (x i) : z.hiHarp.note i (z.radar x) ≤ z.hiHarp.note i x := by
  rw [z.hi_note_apply,z.hi_note_apply,
      ← z.radar_atop (z.inBudget_note i) (full_note i)]
  exact z.radar_owe ..

lemma radar_loss [z.Ukulele] (x μ) : z.hiHarp.loss μ (z.radar x) ≤ z.hiHarp.loss μ x :=
  Instrument.loss_mono _ fun i _ => z.radar_note x i

open Tally in
lemma radar_fid (x) (w : Weights) (X : Pin → z.Z.Pt) :
    fid w (fun i => z.forward (X i)) (z.radar x) ≤ fid w (fun i => z.forward (X i)) x := by
  unfold fid
  apply div_le_div_of_nonneg_right _ (by norm_num)
  focus_sum
  intro i
  apply pow_le_pow_left₀ (Pt.d_nonneg ..)
  simpa only [radar_forward] using z.radar_d x (z.forward (X i))

section


/-- A matched pair of losses: equal when forwarding fitted points,
and no worse upon projecting back into the image. -/
structure Relays (L : Loss z.Z) (M : Loss z.High) : Prop where
  value {x : z.Z.Pt} : x.Fits gS → Tracks (L x) (M (z.forward x))
  project (y : z.High.Pt) : M (z.radar y) ≤ M y

namespace Relays
variable {z} {L : Loss z.Z} {M : Loss z.High}

lemma objective (g : z.Relays L M) (w : Weights)
    {X : Pin → z.Z.Pt} (t : ∀ i, (X i).Fits gS) {x : z.Z.Pt} (p : x.Fits gS) :
    Tracks (L x + fid w X x)
      (M (z.forward x) + fid w (fun i => z.forward (X i)) (z.forward x)) :=
  Tracks.plus z.forward.le (g.value p) (z.forward.track_fid w t p)

lemma prox (g : z.Relays L M) (w : Weights) (X : Pin → z.Z.Pt) (t : ∀ i, (X i).Fits gS) :
    z.forward (L.prox w X) = M.prox w (fun i => z.forward (X i)) := by
  symm
  apply Loss.prox_eq
  generalize M.prox _ _ = y

  obtain ⟨x,p,e⟩ := z.lift_radar y
  apply le_trans _ (add_le_add (g.project y) (z.radar_fid y w X))
  rw [← e]
  exact Tracks.mono_cmp z.forward.le (g.objective w t (L.fits_prox z.forward.le w t))
    (g.objective w t p) (L.prox_le w X x)

end Relays
end

lemma relays_loss [z.Ukulele] (μ : Mix gS (Note z.E)) :
    z.Relays (z.harp.loss (μ.lift (by trop))) (z.hiHarp.loss μ) :=
  ⟨fun p => forward_loss p μ,fun y => z.radar_loss y μ⟩

lemma relays_band [z.Ukulele] {b} (s : Sparse b) (c) :
    z.Relays (z.harp.band (topAudible b) c) (z.hiHarp.band s.audible c) :=
  z.relays_loss (c.sparse s)

variable [z.Ukulele]

/-- Prox steps made of notes faithfully transport.
Use with sparse emissions. -/
theorem forward_prox (μ : Mix gS (Note z.E))
    (w : Weights) (X : Pin → z.Z.Pt) (t : ∀ i, (X i).Fits gS) :
    z.forward ((z.harp.loss (μ.lift (by trop))).prox w X) =
      (z.hiHarp.loss μ).prox w (fun i => z.forward (X i)) := by
  exact (z.relays_loss μ).prox w X t

theorem forward_band_prox {b} (s : Sparse b) (c)
    (w : Weights) (X : Pin → z.Z.Pt) (t : ∀ i, (X i).Fits gS) :
    z.forward ((z.harp.band (topAudible b) c).prox w X) =
      (z.hiHarp.band s.audible c).prox w (fun i => z.forward (X i)) :=
  z.forward_prox (c.sparse s) w X t

end OAI.NumberTheory.RankCircuits.Archive
