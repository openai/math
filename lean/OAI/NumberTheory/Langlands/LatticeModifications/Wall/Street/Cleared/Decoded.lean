module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Vault
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Decode
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared.Song
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Box

/-!
# Integral base change then unconstrained seeds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {z : A} {y : B} {x : P.VertexData A}

lemma Cleared.decoded (h : Cleared a z x) (f : A →+* B) (hf : f z = 0)
    (s : Gauge n E B) :
    ∃ u, Decode (h.song f s) u := by
  -- meet hypotheses for seats.
  obtain ⟨C, _, _, t, he, inj, _⟩ := fraction z h.reg
  let y := VertexData.map (algebraMap A C) x
  have r : Route t x.input (y.travel (fun _ => t)) :=
    y.travel_input (fun _ => t) t (fun _ => rfl)
  have H : Leg z (coin z).pay := ⟨h.reg,(coin z).surj,(coin z).ker⟩
  have hz : Gauge.map (algebraMap A C) 1 = y.travel (fun _ => t) 0 := by rw [map_one]; rfl
  obtain ⟨u, hu⟩ := h.seats H inj he r hz
  replace hu := (h.seats_decode H inj he r hz hu).map ((coin z).lift f hf)
  have : ((coin z).lift f hf).comp (coin z).pay = f := RingHom.ext ((coin z).lift_pay f hf)
  rw [h.map_song, this, map_one, map_one] at hu
  let p : P.Pose a B := (fun b => s b.val.factor, 1)
  exact ⟨_, hu.slide p
    (fun b v => (mul_one s) ▸ h.song_act_seed f s 1 b v)
    (fun i => (one_mul _).symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
