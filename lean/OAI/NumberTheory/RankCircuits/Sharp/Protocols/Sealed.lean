module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Chest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

/-- Tagged in all lanes. -/
def Mark (ι : K →+* F) (b : Band) (m : ℕ) (x : Desk P α) (X : α → N → 𝓞 K) :=
  ∀ i, PowerTag ι b m x (fun a => X a i)

/-- Batch eligible for the band, power and log-width. -/
def Sealed (ι : K →+* F) (b : Band) (m : ℕ) (w : ℝ) (x : Batch P K) :=
  Mark ι b m x.desk x.signal ∧ Cubic w x.signal

variable {ι : K →+* F} {b : Band} {m : ℕ} {v w : ℝ}

namespace Mark
variable {x : Desk P α} {X : α → N → 𝓞 K}

theorem add (h : Mark ι b m x X) {Y} (g : Mark ι b m x Y) :
    Mark ι b m x (X + Y) := fun i => (h i).add (g i)

theorem sub (h : Mark ι b m x X) {Y} (g : Mark ι b m x Y) :
    Mark ι b m x (X - Y) := fun i => (h i).sub (g i)

theorem blank (h : x.Vanish X) : Mark ι b m x X :=
  fun i => (h.comp (fun f => f i)).powerTag


theorem narrow (h : Mark ι b m x X) {c : Band} (sub : c ⊆ b) :
    Mark ι c m x X := fun i => (h i).narrow sub

variable [Spectrum.WAPI] [IsGalois ℚ K]

theorem holds (h : Mark ι b m x X) {y : Desk P β} {p} (e : Holds x y p) :
    Mark ι b m y (X ∘ p) :=
  fun i => (h i).carry (e.signal _)

variable [Laws P]

theorem joined {y : Desk P β} {Y} (h : Mark ι b m x X) (g : Mark ι b m y Y) :
    Mark ι b m (x.pair y) (join X Y) :=
  (h.holds (Holds.fst x y)).add (g.holds (Holds.snd x y))

variable [Fintype N] [Nonempty N]

theorem image (h : Mark ι b m x X) (c : Cubic w X) :
    ∃ y : Batch P K, Sealed ι b m w y ∧ lanes N * y.e = x.H X ∧ lanes N * y.h ≤ x.ht := by
  obtain ⟨y,o,_⟩ := x.image_batch X
  exact ⟨y.batch,⟨o.tagged h,o.cube c⟩,by lcash only [o.e],by lcash only [o.h]⟩

omit [Laws P] in
theorem batch (h : Mark ι b m x X) (c : Cubic w X) (r : Reveal x X)
    {ε : ℝ} (p : 0 < ε) :
    ∃ y : Batch P K, Sealed ι b m w y ∧ lanes N * y.e = x.H X ∧ lanes N * y.h ≤ r.r + ε := by
  obtain ⟨y,o⟩ := r.out (ε / lanes N) (by positivity)
  exact ⟨y,⟨o.tagged h,o.cube c⟩,by lcash only [o.e],by lcash only [o.h]⟩

theorem harvest [Harvest P] (h : Mark ι b m x X) (r : Reveal x X) :
    ((m : ℝ) * b.mu / dimℚ K) * x.H X ≤ r.r := by
  apply le_of_forall_pos_le_add
  intro ε p
  obtain ⟨y,o⟩ := r.out (ε / lanes N) (by positivity)
  have e := (o.tagged h).harvest
  rw [Batch.excess,o.e,mul_div_assoc'] at e
  lcash only [e,o.h]

end Mark

namespace Sealed

variable {x : Batch P K} (h : Sealed ι b m w x)
include h

theorem marked : Mark ι b m x.desk x.signal := h.1
theorem cubic : Cubic w x.signal := h.2
theorem tagged : x.Tagged ι b m := h.1
theorem cube : x.Cube w := h.2

theorem narrow {c : Band} (sub : c ⊆ b) : Sealed ι c m w x :=
  ⟨h.marked.narrow sub,h.2⟩

theorem mono (le : w ≤ v) : Sealed ι b m v x :=
  ⟨h.1,h.cubic.mono le⟩

theorem copy [Spectrum.WAPI] [IsGalois ℚ K] {y} (c : x.Copy y) : Sealed ι b m w y :=
  ⟨c.tagged h.1,c.cube h.2⟩

theorem harvest [Laws P] [Harvest P] [IsGalois ℚ K] :
    0 ≤ x.excess b m := h.tagged.harvest

end Sealed


omit [NumberField K] in
theorem lane_e (x : Batch P K) : lanes x.I * x.e = x.desk.e :=
  mul_div_cancel₀ _ x.N_pos.ne'

omit [NumberField K] in
theorem lane_h (x : Batch P K) : lanes x.I * x.h = x.desk.ht :=
  mul_div_cancel₀ _ x.N_pos.ne'

theorem lane_excess (x : Batch P K) :
    lanes x.I * x.excess b m = x.desk.ht - ((m : ℝ) * b.mu / dimℚ K) * x.desk.e := by
  rw [Batch.excess,mul_sub,lane_h,mul_left_comm,lane_e]

theorem copy_excess {x y : Batch P K} (c : x.Copy y) : y.excess b m ≤ x.excess b m := by
  rw [Batch.excess,Batch.excess,c.e]
  exact sub_le_sub c.h le_rfl

variable [Fintype N] [Nonempty N]

omit [NumberField K] in
theorem lanes_e (x : Batch.On P K N) : lanes N * x.batch.e = x.desk.e := lane_e x.batch
omit [NumberField K] in
theorem lanes_h (x : Batch.On P K N) : lanes N * x.batch.h = x.desk.ht := lane_h x.batch

theorem lanes_excess (x : Batch.On P K N) :
    lanes N * x.batch.excess b m = x.desk.ht - ((m : ℝ) * b.mu / dimℚ K) * x.desk.e :=
  lane_excess x.batch

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
