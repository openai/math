module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner.Calibrate
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Placard

/-!
# Right tags: caps and debt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

open Chorale

variable {d : Day Z (Ax S)}

variable {o : h.Staff} {T : X.Tickets b h.Seat}

open Theater Singer

def gentleTag (T : X.Tickets b h.Seat) (W : Directory o d) (c : Cast Z) :
    (d.right.piece b X N c).TagsAt W.roll.L Z :=
  fun i x q => T i (W.seat i x) 0 (c.tint q)

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma bill_nonneg {κ : Type} [Fintype κ] {B : Singer.Box κ} (hb : B.Valid) (p) :
    0 ≤ B.bill p := by
  apply Finset.prod_nonneg
  intro k _
  unfold Singer.Box.share
  split
  next h => exact sub_nonneg.mpr ((p k).anti (hb.2 k h))
  exact Pitch.nonneg ..

lemma gentle_tiles (s : Headliner d c o T) (W : Directory o d)
    {coin} (ok : Par U (X.buck b) coin) :
    (d.right.piece b X N c).Tiles (d.tempo v) d.Q.ε coin (fun _ _ => 1)
      (W.scale c) (gentleTag T W c) where
  valid := by
    filter_upwards [s.fire.vote] with i vote
    intro x
    refine ⟨fun _ _ h => (vote (W.seat i x)).anti 0 (voice_mono c.embed 0 h), ?_⟩
    intro q
    rw [Day.total_tempo]
    exact (vote (W.seat i x)).killed 0 (c.tint q)
  cap B hb := by
    filter_upwards [s.fire.vote, s.covers ok] with i vote cover
    intro x
    rw [mul_one, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cover (bill_nonneg hb _))
    have h := (vote (W.seat i x)).voiceBill c.embed 0 0 hb
      ((face_pos X b d.ap i _).le) s.dress.casts.mem
    rw [W.scale_read,
      show X.face b d.book.pad i 0 = X.premium b d i from mul_comm _ _] at h
    exact h

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma transfer {δ w v x y : ℝ}
    (hd : 0 < δ) (hw : 0 < w) (hv : 0 < v) (h : x ≤ 2 * y) :
    δ * w / 2 * (v * x) ≤ δ * (y * (v*w)) := calc
  _ ≤ δ * w / 2 * (v * (2*y)) := by gcongr
  _ = _ := by ring

lemma debt (s : Headliner d c o T) (W : Directory o d)
    {coin} (ok : Par U (X.buck b) coin) :
    ∃ v' : (d.right.piece b X N c).Raw,
      (d.right.piece b X N c).sound.sub v' = (d.right.piece b X N c).cues.base ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ i in U.f, ∀ x,
        gap (Singer.tail ((d.tempo v i).x + (d.tempo v i).w)
          (gentleTag T W c i x 0)) (v' i) ≤ δ * (coin i * (d.tempo v i).w) := by
  obtain ⟨z, showz, -, cheap⟩ := s.fire.gilt
  refine ⟨fun i => dunk (v.width i * (d.x+d.w)) (z i), ?_, ?_⟩
  · have low := (showz.lower (d.x+d.w)).val
    have tr := s.fire.mint.track (N.goodCone.toWing h.center) 0
    have shift : d.book.H - (d.x+d.w) = d.y := by
      change (d.x+d.y+d.w) - _ = _
      ring
    rw [tr.slide _ (add_nonneg d.x0 d.wp.le), shift, s.site.here] at low
    exact low
  · intro δ pos
    filter_upwards [cheap _ (half_pos (mul_pos pos d.wp)),
      ok.discount (show (1:ℝ)<2 by norm_num)] with i hi ok'
    intro x
    have tgt := (hi (W.seat i x)).trans (transfer pos d.wp (v.width_pos i) ok')
    change gap (dunk (v.width i*d.x + v.width i*d.w)
      (T i (W.seat i x) 0 (c.tint 0))) _ ≤ _
    rw [← mul_add, show c.tint 0 = 0 from voice_zero _]
    exact (dunk_gap _ _ _).trans tgt

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner
