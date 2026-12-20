module
public import OAI.NumberTheory.RankCircuits.Lantern.Caption
public import OAI.NumberTheory.RankCircuits.Lantern.Reecho

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Playbill
open NSA XTR.Lookup

set_option synthInstance.maxSize 4096

variable {E : EC.Env}

/-- A chart chooses a packet recoding for each actor row. -/
abbrev Chart (E : EC.Env) := Tile ⟶ᵢ Registry E ⟶ᵢ HPerm (Packet E)
abbrev Theatre (E : EC.Env) := Tile ⟶ᵢ Registry E ⟶ᵢ Spool E

@[internal] def showtime (T : Theatre E) : HPerm (Actor E) :=
  ★[r:=rack,j:=job E](
    (r.stationSeat j).permCongr
      (Equiv.prodCongrRight (fun t => Equiv.prodCongrRight (T t))))

lemma showtime_sat (T : Theatre E) (t r d w) :
    showtime T (satActor t r d w) =
      satActor t r (ifst (T t r (ipair d w))) (isnd (T t r (ipair d w))) := by
  standardize
  change (Rack.stationSeat _ _).permCongr _ (Rack.stationSeat _ _ (t,r,d,w)) = _
  rw [Equiv.permCongr_apply]
  simp; rfl

lemma showtime_one {T : Theatre E} (h : ∀ t r, T t r = 1) : showtime T = 1 := by
  standardize with h
  apply Equiv.ext; intro a
  obtain ⟨⟨t,r,d⟩,rfl⟩ := (Rack.stationSeat _ _).surjective a
  rw [Equiv.permCongr_apply]
  simp [h]

lemma showtime_mul {T A B : Theatre E} (h : ∀ t r, T t r = A t r * B t r) :
    showtime T = showtime A * showtime B := by
  standardize with h
  apply Equiv.ext; intro a
  obtain ⟨⟨t,r,d⟩,rfl⟩ := (Rack.stationSeat _ _).surjective a
  simp [Equiv.permCongr_apply,h]

@[internal] def screen (p : Chart E) : HPerm (Actor E) :=
  showtime (opack fun t => opack fun r => hpayload (hitEar (p t r)))

lemma screen_sat (p : Chart E) (t r d w) :
    screen p (satActor t r d w) = satActor t r d (hitEar (p t r) w) := by
  rw [screen,showtime_sat]; standardize; rfl

lemma as_sat (a : Actor E) : ∃ t r d w, a = satActor t r d w := by
  standardize
  obtain ⟨⟨t,r,d,w⟩,rfl⟩ := (Rack.stationSeat _ _).surjective a
  exact ⟨t,r,d,w,rfl⟩

/-- Ear in the common chart (the screen pushes common-chart actors forward). -/
@[internal] def decode (p : Chart E) (a : Actor E) : Ear E :=
  (hitEar (p (ifst a) (ifst (isnd a))))⁻¹ (seen a)

@[simp] lemma decode_screen (p : Chart E) (a : Actor E) :
    decode p (screen p a) = seen a := by
  obtain ⟨t,r,d,w,rfl⟩ := as_sat a
  simp [screen_sat,decode]

@[simp] lemma tile_screen (p : Chart E) (a : Actor E) :
    ifst (screen p a) = ifst a := by
  obtain ⟨t,r,d,w,rfl⟩ := as_sat a; simp [screen_sat]

@[internal] def frame (g : Program E) (p : Chart E) : Theatre E :=
  opack fun t => opack fun r => g (p t r)

lemma frame_row (g : Program E) (p : Chart E) (t r) : frame g p t r = g (p t r) := by
  standardize; rfl

variable {n : ℕˢ} (g : HFin n ⟶ᵢ Program E) (p : Chart E)

@[internal] def column (t r) := opack fun i => g i (p t r)

@[internal] def celluloid (j : ℕˢ) : Theatre E :=
  opack fun t => opack fun r => hsuffix (column g p t r) j

lemma celluloid_row (j t r) : celluloid g p j t r = hsuffix (column g p t r) j := by
  standardize; rfl

@[internal] def playhead (j : ℕˢ) := showtime (celluloid g p j)

lemma playhead_end : playhead g p n = 1 :=
  showtime_one fun t r => by rw [celluloid_row,hsuffix_end]

lemma playhead_step (i) :
    playhead g p (hval i) = showtime (frame (g i) p) * playhead g p (hval i+1) := by
  apply showtime_mul
  intro t r
  rw [celluloid_row,hsuffix_mul,frame_row,celluloid_row]
  standardize; rfl

/-- Script product on an admissible chart. -/
lemma playhead_screen {I} {X : Packet E ⟶ᵢ I} {s cat} (h : Script X s cat g)
    (ok : ∀ t r, p t r ∈ cat ∧ Preserves X s (p t r)) :
    playhead g p 0 = screen p := by
  unfold playhead screen
  apply congrArg showtime
  refine arr_ext fun t => arr_ext fun r => ?_
  rw [celluloid_row,hsuffix_zero]
  have e := h.2 _ (ok t r).1 (ok t r).2
  standardize with e; exact e

end OAI.NumberTheory.RankCircuits.Igneous.Playbill
