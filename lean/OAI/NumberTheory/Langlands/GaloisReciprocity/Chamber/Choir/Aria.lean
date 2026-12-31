module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Gala
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.OctaveFrame
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore

/-!
# Fee control of row, column and cooling-axis scripts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

namespace Choir
variable {ι : Type} [Finite ι] (z : Choir m s ι)

abbrev page (j : I → ℕ) := (z.recipe j).box

variable [DecidableEq ι] (k : ι)

def aria (q : Side) : z.Lyric := fun i => (z.flute i).toot k q

def shift (g : z.Auto) (d : z.Lyric) : z.Lyric :=
  fun i l => (z.flute i).move (g i) (d i l)

def rest : z.Lyric := fun i _ => (z.flute i).ice k .low

lemma hum_shift (g : z.Auto) (q : Side) :
    ∀ᶠ i in U.f, ∀ l, Hum (z.shift g (z.aria k q) i l) 1 := by
  filter_upwards [z.mass] with i mass l
  unfold shift aria Flute.move Flute.toot
  apply Hum.run
  apply Hum.run
  unfold Station.ping
  have h := (z.r i).T.hum_tag (Thermal.target ((z.r i).action q l)) (Thermal.polarity q)
  rw [mass] at h
  cases q <;> norm_num [Thermal.polarity] at h <;> exact h

lemma hum_rest :
    ∀ᶠ i in U.f, Hum ((z.flute i).ice k .low) 1 := by
  filter_upwards [z.mass] with i mass
  unfold Flute.ice Bank.axis Bank.marker
  apply Hum.run
  have h := (z.r i).T.hum_tag ((z.flute i).b.g.coord k) (-1)
  rw [mass] at h
  norm_num at h
  exact h


omit [DecidableEq ι] in
lemma page_mid {j} (hc : s.Center j) (X : Crumb) :
    ∀ᶠ i in U.f, (s i).Mid (z.page j X i) :=
  hc.mid _

omit [DecidableEq ι] in
lemma page_len (j X i) : (z.page j X i).band.len = X.band.len := by
  simp [page, Recipe.box, physical]
  rfl

omit [DecidableEq ι] in
lemma dry_slot (j X i) :
    ((z.dry j X).X i).Sound ∧ ((z.dry j X).X i).rank = 1 :=
  ⟨(z.g i).scene_sound (z.law.sound i).toSlotLaw _,
    ((z.law.sound i).slot_rank _).mpr (box_mass_pos ..)⟩

omit [DecidableEq ι] in
lemma sung (j) (d : z.Lyric) (hd : ∀ᶠ i in U.f, ∀ k, Hum (d i k) 1)
    (cp : ∀ l a δ : ℝ, 0 < l → 1 ≤ a → 0 < δ →
      ∃ c > 0, ∀ X : Crumb, l ≤ X.band.len →
        ∀ᶠ i in U.f, Coupon ((z.g i).F.fee _) ((z.dry j X).see d i)
          a (c * formatCost (z.page j X i)) δ) :
    z.Sung j d where
  hum := hd
  stub l t ε hl he := by
    obtain ⟨a,ha,δ,hp,k,hk,f⟩ := Coupon.threshold t he
    obtain ⟨c,hc,u⟩ := cp l a δ hl ha hp
    refine ⟨c/k,by positivity, fun X hx => ?_⟩
    filter_upwards [hd,u X hx] with i h w
    exact f c hc _ _ _ (draw_hum (z.dry_slot j X i).1 (z.dry_slot j X i).2 zero_le_one
      (fun _ => Hum.run (h _) _)) w


lemma shift_sung {j} (hc : s.Center j) (g : z.Auto) (q : Side) :
    z.Sung j (z.shift g (z.aria k q)) := by
  apply z.sung _ _ (z.hum_shift k g q)
  intro l a δ hl ha hd
  obtain ⟨c,hc',u⟩ := z.law.offers l a δ hl ha hd
  refine ⟨c,hc',fun X h => ?_⟩
  filter_upwards [u,z.page_mid hc X] with i off mid
  exact (z.flute i).coupon k off (z.dry_slot j X i).1 mid
    (by rwa [z.page_len]) (g i) q

lemma aria_sung {j} (hc : s.Center j) (q : Side) : z.Sung j (z.aria k q) := by
  let id : z.Auto := fun _ => .refl _ _
  have e : z.shift id (z.aria k q) = z.aria k q := by
    funext i l
    have w : ((z.flute i).b.substGate (id i)).port = Port.refl _ := rfl
    rw [shift,Flute.move,w,Rack.run_refl]
  exact e ▸ z.shift_sung k hc id q


lemma rest_sung (j) : z.Sung j (z.rest k) := by
  apply z.sung _ _ ((z.hum_rest k).mono fun i h l => h)
  intro l a δ _ ha hd
  obtain ⟨C,hc,v⟩ := z.law.format
  obtain ⟨r,hr,d⟩ : ∃ r ≥ a, √(12*1^2*Real.exp (-r)) ≤ δ := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (12*1^2)).sqrt
    rw [mul_zero,Real.sqrt_zero] at h
    exact ((eventually_ge_atTop a).and (h.eventually (ge_mem_nhds hd))).exists
  have rp := zero_lt_one.trans_le (ha.trans hr)
  refine ⟨2*r*C, by positivity, fun X _ => ?_⟩
  filter_upwards [z.hum_rest k] with i dh
  simp only [Podium.see, (z.dry_slot j X i).1.draw_const]
  refine (Coupon.play_hum _ _ (dh.run _) 1 r zero_lt_one (by simp) rp.le).mono
    (by simpa) ?_ d
  rw [(z.law.sound i).fee_total ((v i).regular _ _), mul_one, mul_assoc (2*r)]
  exact mul_le_mul_of_nonneg_left ((v i).energy _ _) (by positivity)


variable (j : I → ℕ) (X : Crumb) (W : Window)

def dRow : (z.dry j X).b.Sensor := fun i => (z.r i).f.row

def dKick : (z.dry j X).b.Kick := fun i => (z.flute i).button

def wRow (l : I → ℤ) : (z.wet j X W).b.Sensor := fun i a =>
  (z.r i).f.row ((z.ap j X W i).addr (l i) a)

def wKick : (z.wet j X W).b.Kick := fun i a =>
  (z.flute i).button ((z.ap j X W i).addr 0 a)

lemma d_row :
    (z.dry j X).b.row k (z.dRow j X) = z.dEnd j X (z.aria k .low) := by
  funext i a
  exact (z.flute i).row k id a

lemma d_col :
    (z.dry j X).b.col k (z.dKick j X) = z.dEnd j X (z.aria k .high) := by
  funext i a
  exact (z.flute i).col k id a

lemma w_row (l : ℤ) :
    (z.wet j X W).b.row k (z.wRow j X W (fun _ => l)) = z.wEnd j X W l (z.aria k .low) := by
  funext i a
  exact (z.flute i).row k ((z.ap j X W i).addr l) a

lemma w_col :
    (z.wet j X W).b.col k (z.wKick j X W) = z.wEnd j X W 0 (z.aria k .high) := by
  funext i a
  exact (z.flute i).col k ((z.ap j X W i).addr 0) a

end Choir
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

