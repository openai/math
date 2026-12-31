module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Steam
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Bleach
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Launchpad
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Slate.SlateBatch
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Marker.MarkProfile
import OAI.NumberTheory.Langlands.RampLevels
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Movement payload for a source

At one packet width: for each request already served on search
stages, deliver stamped mail if we have dye for its markers.
Via exact movement of marker tints through the trail (carrying
solar pigments) and painting.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

namespace Heat

open Dawn ArithmeticGeometry.Langlands.Adic Restr Restr.Packet

variable {K P : GField} {r : Request K P} {S : Press r}
  {Ω Ξ : Type} {D : ℝ} {L : Panel.Law (Ω × Ξ)}
  {A : Source S (Ω × Ξ) D} {v : FinPlace P}

def patch (A : Source S (Ω × Ξ) D) (m : Marker K.G) := A.pad (m.band.profile m.order)
def Dyed (A : Source S (Ω × Ξ) D) (m : Marker K.G) := A.Dye (m.band.profile m.order)

theorem Dyed.rank {m} (h : Dyed A m) : rk (patch A m) = K.d * m.mass :=
  (Source.Dye.rank h).trans m.profile_meter

theorem pigment_solar (m) (N) (w) : Steam.Solar (pigment S D v m N w) := by
  refine ⟨vat S D m N w, (Score.ramp_bounded _).scale _, ?_, rfl⟩
  rw [← Score.zero_scale (N * w)]
  exact Score.scale_mono (Score.ramp_nonneg _) _

theorem Dyed.paint (w : PosReal) {N : ℝ} (hn : 1 ≤ N)
    {m} (h : Dyed A m) :
    Paint (Q := A.hall v) w (patch A m)
      ((A.resonance v).R w (pigment S D v m N w))
      (K.d * m.mass) (10 / N) := by
  have hw : w.val ≤ N * w := le_mul_of_one_le_left w.property.le hn
  refine ⟨h.rank, h.le v (w.property.trans_le hw) w.property.le hw, ?_⟩
  refine (h.bound v (w.property.trans_le hw) w.property.le hw).trans ?_
  rw [m.profile_meter, mul_comm _ w.val]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg w.property.le ?_)
  · rw [mul_comm N, div_mul_eq_div_div, div_self w.property.ne']
    exact div_le_div_of_nonneg_right (by norm_num) (zero_le_one.trans hn)
  · rw [← h.rank]; exact rk_nonneg _

def shade (A : Source S (Ω × Ξ) D) (v) (w : PosReal) (m : Marker K.G) :=
  A.ar.sp v (patch A m) 0 w

variable [EN.Env] [Finite Ω] [Nonempty Ω] (ρ : Gp v.p → K.G)
  {δ : ℝ} {f : PosReal → Stage S.rooms (S.tile D) (Ω × Ξ)}
  (bs : ∀ i, Basket (f i).ladder (f i).X v v.p δ)

def Fuel (A : Source S (Ω × Ξ) D) (b : Basket A.ladder A.X v v.p δ) : Prop :=
  ∀ (q : Slate K.G (Probe Ω (p := v.p))) (s : Shot q.q),
    (∀ i, Served ρ q s (f i) (bs i)) → q.Batch ρ s (Dyed A) →
      b.Carries q s (Stamped q ρ K.d (shade A v q.w) (shade A v q.v))

theorem fuel [CabinetAPI] [Win.RoomAPI]
    (ha : A.Good L) (t : Trail f L A.toCartridge) :
    ∃ b, Fuel ρ bs A b := by
  obtain ⟨b,hb⟩ := Steam.delivered t bs
  refine ⟨b, ?_⟩
  intro q s al dy
  unfold Served Basket.Carries at al
  choose Fs hm hc using al
  obtain ⟨F,hf,flow⟩ := hb Fs hm
  refine ⟨F, hf, ?_⟩
  intro m hm
  obtain ⟨dy₀,dys⟩ := dy m hm
  have le := flow _ _ (fun _ => pigment_solar ..) (fun i => hc i m hm)
  refine toll_paint (ha.tower.tower.valid 0) F _ _ _ _ ?_ ?_ _ _
    (fun _ => Steam.lift_tint t _ _) (Steam.lift_tint t _ _) le
  · intro j
    have he : (q.src ρ s m j).mass = m.mass := Marker.mass_shift ..
    rw [← he]
    exact (dys j).paint q.w q.high
  · have he : (q.tgt ρ m).mass = m.mass := Marker.mass_shift ..
    rw [← he]
    exact dy₀.paint q.v q.high

end Heat
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
