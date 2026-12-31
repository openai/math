module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Cross
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Panel

/-!
# Tone couplings on crossings

`Match` allows alternatives on both ends, to handle the two
directions of coupling uniformly. When passing specifications
through different ports, we ask that the ports agree on W and
keep stable codes close; see `Link`.

Only leaf estimates here, after mixing alternatives across tile pairs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage


variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}
  {b c : Band}

namespace Cross

variable (x : Cross L b c)

/-- The sensor hypotheses apply. -/
structure InReach (F : ℝ) : Prop where
  low : FitsBand F b
  high : FitsBand F c
  good : M.good x.p
  delay : log x.p.val ≤ F

structure Match (lo hi : Bool → Tone D) (branch : x.Tile → Bool) : Prop where
  same (j k : Bool) : (lo j).t = (hi k).t
  code (t : x.Tile) (ht : x.Touch t) :
    (lo (branch t)).code .low b t.1 = (hi (branch t)).code .high c t.2

variable {K n : ℕ} [NeZero n] {F : ℝ}

lemma match_down (h : D.Good K F n) (r : x.InReach F) :
    ∃ lo branch, x.Match lo (fun _ => .treble D) branch ∧
      ∀ j, (lo j).Tuned K F b := by
  classical
  obtain ⟨key,sh,track⟩ := h.to_low r.high r.low _ r.good r.delay
  let lo : Bool → Tone D := fun j => ⟨false,key j⟩
  have select (t : x.Tile) (ht : x.Touch t) :
      ∃ j, (lo j).code .low b t.1 = (Tone.treble D).code .high c t.2 := by
    obtain ⟨u,v,w,y,z⟩ := ht
    obtain ⟨j,e⟩ := track t.2 t.1 v u y w z
    exact ⟨j, (e false).symm⟩
  choose! branch hb using select
  exact ⟨lo,branch,⟨fun _ _ => rfl, hb⟩, fun j => ⟨rfl,sh j⟩⟩

lemma match_up (h : D.Good K F n) (r : x.InReach F)
    (a : Tone D) :
    ∃ hi branch, x.Match (fun _ => a) hi branch := by
  classical
  obtain ⟨key,_,track⟩ := h.to_high r.low r.high _ r.good r.delay a.key
  let hi : Bool → Tone D := fun j => ⟨a.t,key j⟩
  have select (t : x.Tile) (ht : x.Touch t) :
      ∃ j, a.code .low b t.1 = (hi j).code .high c t.2 := by
    obtain ⟨u,v,w,y,z⟩ := ht
    obtain ⟨j,e⟩ := track t.1 t.2 u v w y z
    exact ⟨j, e a.t⟩
  choose! branch hb using select
  exact ⟨hi,branch,fun _ _ => rfl, hb⟩

variable {B : Alphabet}

structure Link (K : ℕ) (F : ℝ) (u v : x.Tile → Port D.carrier B) : Prop where
  agree (t) : (Port.left _ _).trans (u t) = (Port.left _ _).trans (v t)
  stable (t) (ht : x.Touch t) {q} (h : D.Stable K F q) :
    dist (L.S.run (u t) q) (L.S.run (v t) q) ≤ K / √F

lemma link_refl (K : ℕ) (F : ℝ) (u : x.Tile → Port D.carrier B) :
    x.Link K F u u :=
  ⟨fun _ => rfl, fun _ _ {_} _ => by rw [dist_self]; positivity⟩

variable {x} {lo hi : Bool → Tone D} {branch : x.Tile → Bool} {u v : x.Tile → Port D.carrier B}

lemma code_dist (hx : x.Live) (hd : D.Good K F n) (r : x.InReach F)
    (e : x.Match lo hi branch) (l : x.Link K F u v) :
    dist
        (x.mosaic.channels u (x.mosaic.mix branch
          (fun k => x.left.flag ((lo k).note .low b .code))))
        (x.mosaic.channels v (x.mosaic.mix branch
          (fun k => x.right.flag ((hi k).note .high c .code)))) ≤ K / √F := by
  apply hx.dist_le (by positivity)
  intro t ht
  simp only [Mosaic.channels, Mosaic.mix, hx.pick, Beam.flag_run,
    hx.left, hx.right, Tone.note_code]
  rw [(lo _).proj_code _ _ hx.works.sound.toSlotLaw,
    (hi _).proj_code _ _ hx.works.sound.toSlotLaw,
    Beam.flag_play, Beam.flag_play,
    ← Screen.play_run, ← Screen.play_run, Screen.dist_play, ← e.code t ht]
  exact (mul_le_of_le_one_left dist_nonneg (x.Sub t).rank_le_one).trans
    (l.stable t ht (hd.localCode .low r.low _ _ _).2)

def echoDrift (x : Cross L b c) (D : L.Sensor N) (t : Bool) :=
  dist
    (x.left.flag ((L.atBand .low b).flag (D.echo t)))
    (x.right.flag ((L.atBand .high c).flag (D.echo t)))

private lemma same_reed {a f : Tone D} (s : Side) (g : Band) (d : Reed) (e : a.t = f.t) :
    a.reed s g d = f.reed s g d := by
  cases d
  · simp only [Tone.reed, e]
  · rfl
  · rfl

lemma reed_dist (e : x.Match lo hi branch) (l : x.Link K F u v) (d : Reed) :
    dist
        (x.mosaic.channels u (x.mosaic.mix branch
          (fun k => x.left.flag ((lo k).note .low b (.reed d)))))
        (x.mosaic.channels v (x.mosaic.mix branch
          (fun k => x.right.flag ((hi k).note .high c (.reed d))))) ≤
      x.echoDrift D (lo false).t := by
  let a := lo false
  have left (j) : (lo j).reed .low b d = a.reed .low b d :=
    same_reed _ _ _ ((e.same j false).trans (e.same _ _).symm)
  have right (j) : (hi j).reed .high c d = a.reed .high c d :=
    same_reed _ _ _ (e.same _ _).symm
  simp only [Tone.note_reed, left, right, Mosaic.mix_const]
  rw [Beam.flag_run, Beam.flag_run, Mosaic.channels_run, Mosaic.channels_run,
    funext l.agree, Mosaic.channels_dist]
  cases d
  · exact le_rfl
  all_goals
    simp only [Tone.reed, Beam.flag_play, dist_self]
    exact dist_nonneg

end Cross

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
