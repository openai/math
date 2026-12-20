/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Sound
public import OAI.NumberTheory.RankCircuits.Harp.Range

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Dynamo Harp
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

/-- Vivid spectral actions. -/
def sounds : Set z.Z.Aut := {i | ∃ u, Vivid u ∧ i = z.sound u}

theorem mem_sounds {u} (a : Vivid u) : z.sound u ∈ z.sounds := ⟨u,a,rfl⟩

theorem sounds_comm : ∀ i ∈ z.sounds, ∀ j ∈ z.sounds, Commute i j := by
  rintro _ ⟨_,a,rfl⟩ _ ⟨_,b,rfl⟩
  exact z.sound_comm a b

theorem mute_owe {u} (a : Vivid u) (b) : Loss.Mute z.sounds (Loss.owe (z.sound u) b) :=
  Loss.mute_owe (z.mem_sounds a) b

theorem mute_note (i) : Loss.Mute z.sounds (z.harp.note i) :=
  z.mute_owe (.note i) _

theorem mute_loss (μ) : Loss.Mute z.sounds (z.harp.loss μ) :=
  Mix.mute_loss _ z.harp.legal_note _ fun i _ => z.mute_note i

theorem mute_band {b} (a : Audible topS b) (s) : Loss.Mute z.sounds (z.harp.band a s) :=
  z.mute_loss _

theorem mute_dense (s) : Loss.Mute z.sounds (z.harp.dense s) := z.mute_band _ _

theorem range_mute {b} (a : Audible topS b) {s : Score z.E} {S : Set z.Z.Aut}
    (h : s.Range b (fun i => z.sound (noteLine i) ∈ S)) :
    Loss.Mute S (z.harp.band a s) :=
  Mix.mute_loss _ z.harp.legal_note _ fun i hi => Loss.mute_owe (h i hi) _

theorem range_silent {b} (a : Audible topS b) {s : Score z.E} {f : z.Z.Aut}
    (h : s.Range b (fun i => Commute f (z.sound (noteLine i)))) (X) :
    z.harp.band a s (f X) = z.harp.band a s X :=
  (z.range_mute (S := {j | Commute f j}) a h).silent (fun _ hj => Commute.symm hj) _

variable {L M : Loss z.Z}

theorem silent (h : Loss.Mute z.sounds L) {u} (a : Vivid u) (X) :
    L (z.sound u X) = L X :=
  h.silent (fun _ hi => z.sounds_comm _ hi _ (z.mem_sounds a)) X

theorem prox_sound (h : Loss.Mute z.sounds L) {u} (a : Vivid u) (w X) :
    z.sound u (L.prox w X) = L.prox w (fun p => z.sound u (X p)) :=
  L.commute w X _ (z.silent h a)

theorem mutual_prox (h : Loss.Mute z.sounds L) (k : Loss.Mute z.sounds M)
    (w : Weights) (X) : L (M.prox w X) ≤ w.E (fun p => L (X p)) :=
  h.cross k z.sounds_comm _ _

end OAI.NumberTheory.RankCircuits.Archive
