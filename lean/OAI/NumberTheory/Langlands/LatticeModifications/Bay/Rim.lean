module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Tide
public import OAI.NumberTheory.Langlands.LatticeModifications.Bite
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Displace

/-!
# Coverage at one tier and the joint-link price difference

On a cable the price at aperture j is raised all the way to j*t.
Hence the associated poster coverage on a cable tier. Also,
changing j here literally lowers the poster. The change
in plate price is exactly a clip from the higher poster.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {j t : ℝ}

lemma link_gold (hj : 0 ≤ j) (ht : 0 ≤ t) : Gold (j*t) (link s Ω j t) :=
  fun _ => link_bounds Ω _ hj ht

private lemma link_cast {q₁ q₂ q : l.Quake} (h₁ : q₁ = q) (h₂ : q₂ = q)
    {x : q₁.Pair} {y : q₂.Pair} {w g} (h : x.Link y w t g) :
    (Spire.castPair h₁ x).Link (Spire.castPair h₂ y) w t g := by
  subst q₁ q₂
  exact h

lemma link_eq_of_linked {y : ℕ → S.QuakeShape} {v : Venue l y}
    {Z : Finset ℕ} {r : v.Pose Z} (e : Z = s.slots) (hs : s.Stays v)
    (h : r.Linked s.x s.y s.w t Ω) :
    link s Ω j t (hs.both e r) = j*t := by
  obtain ⟨_,_,g,hg,h⟩ := h
  exact ite_eq_left ⟨g,hg,link_cast _ _ h⟩

variable [GenericKit.{0}] [VelocityKit.{0}] {H : Fleet R p}
variable {fit : l.Quake → Prop} {d : Ride H fit} {A : Badges}
  {g : d.I → Mirror.Gear} {b : Custodian.Books g} {k : d.Train g b}

abbrev round (d : Ride H fit) : H.Round d.I where
  C := d.C
  D i := (d.q i).vox
  has i := (d.member i).has

lemma legitimate (sub : A ⊆ d.mask) : d.r.Valid d.U A :=
  d.climate.valid (d.valid.sub sub)

variable [Serre.Available.{0}]

namespace Tide

variable {X : Type*} {site : ∀ i, d.r.poses A i → X} {c : ℝ} (w : Tide site k c)

theorem clip_gain {a a' : X → ℝ} (ha : Gold c a) (ha' : Gold c a')
    {h : ℝ} (hh : 0 ≤ h) (he : ∀ x, a x = max (a' x - h) 0) :
    clip (d.poster site w.valid a') ⊥ h = (d.journal site k).gain a a' := by
  have e x : d.headline site a x = max (d.headline site a' x - h) 0 := by
    refine tendsto_nhds_unique (ha.tendsto site x) ?_
    exact (((ha'.tendsto site x).sub_const h).max tendsto_const_nhds).congr
      fun _ => (he _).symm
  have f := (w.prints ha).forms
  have f' := (w.prints ha').forms.lower hh
  have eq : d.poster site w.valid a = lower h (d.poster site w.valid a') := by
    apply le_antisymm
    · apply f.le
      intro x hx
      rw [e]
      rcases max_choice (d.headline site a' x - h) 0 with e | e <;> rw [e]
      · exact f'.covers x hx
      · exact Surface.zero' ..
    · exact f'.mono f fun x _ => by rw [e]; exact le_max_left ..
  rw [clip, ←eq, Snapshot.gap_bot, Snapshot.gap_bot, Custodian.Register.gain,
    (w.prints ha).value, (w.prints ha').value]

lemma link_clip {site : ∀ i, d.r.poses A i → s.Pair} (w : Tide site k (j*t))
    (hj : 0 ≤ j) (ht : 0 ≤ t) {h} (hh : 0 ≤ h) (hle : h ≤ j) :
    clip (d.poster site w.valid (link s Ω j t)) ⊥ (h*t) =
      (d.journal site k).gain (link s Ω (j-h) t) (link s Ω j t) := by
  refine w.clip_gain
    ((link_gold (sub_nonneg.mpr hle) ht).mono
      (mul_le_mul_of_nonneg_right (sub_le_self _ hh) ht))
    (link_gold hj ht) (mul_nonneg hh ht) fun x => ?_
  unfold link
  split
  · rw [←sub_mul, max_eq_left (mul_nonneg (sub_nonneg.mpr hle) ht)]
  · rw [max_eq_right (sub_nonpos.mpr (mul_nonneg hh ht))]

lemma inlet {hs : ∀ i, s.Stays (d.r.v i)} {e : A.slots = s.slots}
    (w : Tide (A := A) (fun i => (hs i).both e) k (j*t))
    (hj : 0 ≤ j) (ht : 0 ≤ t) (n : ℕ) :
    (d.box.surface A w.valid).Covers
      (d.poster (fun i => (hs i).both e) w.valid (link s Ω j t))
      (d.r.inlet A d.v (d.r.berth d.U A n) s.x s.y s.w t Ω) (fun _ => j*t) := by
  have ha : Gold _ (link s Ω j t) := link_gold hj ht
  intro x hx
  have hm := d.r.berth_subset_home d.U A n hx.1
  apply Surface.down' _ ((w.prints ha).forms.covers x hm)
  refine ge_of_tendsto (ha.tendsto _ x) ?_
  have seen : ∀ᶠ p in x.f, p.2.Linked s.x s.y s.w (d.v.width p.1*t) Ω := hx.2
  filter_upwards [seen] with p hp
  rw [d.width, one_mul] at hp
  exact (link_eq_of_linked e (hs p.1) hp).ge

end Tide
end OAI.NumberTheory.Langlands.LatticeModifications.Bay
