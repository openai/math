module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Lobby
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Engine
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Spot
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Octave
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Tone
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Track
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Span

/-!
# Density recovery
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Sky MeasureTheory
variable {o : Venue K} {f : Flight o} {A B : ℝ}

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V
local notation "P₁" => deck (P.outer I)
local notation "v₁" => high (v.outer V)
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable [(V.prod U).CI]
variable {X Y Z : Estate C V P v K F}

variable {L H : ℝ} {hl : 0 < L} {hh : 0 < H}

namespace Spot
variable (x : Spot o X B)

lemma image_through (g : x.Row) (hh : 0 < H) :
    x.image f (g ⊓ x.flag.cut B H) = x.image f g := by
  have top := x.upper f hh
  have lo := (x.screen f).lo_le_hi.trans top
  have e : x.see (g ⊓ x.flag.cut B H) = x.see g ⊓ x.see (x.flag.cut B H) :=
    rise_inf P₀ v₀ x.base _ _
  rw [image, e, ← sup_inf_assoc_of_le _ lo, inf_assoc, inf_eq_right.mpr top]
  rfl

abbrev tray (hl : 0 < L) (hh : 0 < H) := x.flag.width x.hd x.warm hl hh

variable (j : Shot (x.tray hl hh) B)

lemma aperture_val (hl : 0 < L) (hh : 0 < H) {p} (hp : p ≤ L) :
    ((x.tray hl hh).J p).val = x.flag.cut p H := by
  change x.flag.cut (min p L) H = _
  rw [min_eq_left hp]

lemma frameShot (tune : x.Tuned j.focus.val f) :
    ∃ p : (ι → ℝ) → ℝ, Print j p ∧
      Tone (x.screen f) (x.image f j.focus.val) j.lo j.hi p := by
  have agree : j.focus.val ⊓ x.flag.cut B H = lower j.t j.a.val := by
    rw [← rankIcc_lower_bot, ← j.agree, ← x.aperture_val hl hh j.B_le]; rfl

  have through : x.image f j.focus.val = x.image f (lower j.t j.a.val) := by
    rw [← agree, x.image_through _ hh]
  have low := j.lo_hi.trans j.hi_le
  have wide : 0 < H - j.t := sub_pos.mpr (j.lt.trans_le j.t'_le)
  obtain ⟨p, tone⟩ := (x.frays _ f tune).tone j.lo_hi j.hi_le (by
    rw [through, ← x.marks f low wide]
    apply x.image_mono
    rw [JetFlag.cut, ← (x.flag.shaft _).lowers j.t_nonneg wide.le, sub_add_cancel,
        ← JetFlag.cut, ← x.aperture_val hl hh (low.trans j.B_le)]
    exact lower_mono _ j.lo_a) (by
    rw [through, ← x.marks f j.hi_le hh]
    apply x.image_mono
    rw [← x.aperture_val hl hh (j.hi_le.trans j.B_le)]
    exact (lower_le _ _).trans j.a_hi)
  have mass : (x.tray hl hh).u * (∫ w, p w) = x.mass f (lower j.t j.a.val) := by
    rw [mass, ← through]; exact tone.mass
  refine ⟨p, ⟨tone.meas, fun w => (tone.range w).1, fun w => (tone.range w).2,
    tone.hi, tone.lo, ?_, ?_⟩, tone⟩
  · rw [mass]
    have k := x.lower_tail f hh (lower j.t j.a.val) (by rw [← agree]; exact inf_le_right)
      (sub_pos.mpr j.lt)
    rw [← lower_add (sub_pos.mpr j.lt).le j.t_nonneg, sub_add_cancel] at k
    intro s hs
    rw [rankIcc_clip, rankIcc_lower_bot]
    exact k s hs
  · intro w hw hw'
    rw [mass, rankIcc_gap, rankIcc_lower_bot, rankIcc_lower_bot]
    exact x.upper_secant f _ hw hw'
end Spot

variable {Q : Aperture ι} {t : Tolerance}

lemma Spot.cross {s} (hs : X.Couple Y Z s)
    (x : Spot o X A) (y : Spot o Y B) (z : Spot o Z (A+B))
    (j : x.watt.gain.Feeds y.watt.gain z.watt.gain) (f : Flight o)
    {p : x.Row} {q : y.Row} {r : z.Row}
    (hp : ((P₀).split v₀ ((s.outer V).watt x.watt y.watt z.watt j)).Sees p q r) :
    (trio x.knob y.knob z.knob s (feed _ _ _ j)).Test
      (x.image f p) (y.image f q) (z.image f r) := by
  have h := trio_splits x.knob y.knob z.knob (feed _ _ _ j) hs
    (x.stand f) (y.stand f) (z.stand f)
  have up := rise_test P₀ v₀ ((s.outer V).watt x.watt y.watt z.watt j)
    (x := fun _ => p) (y := fun _ => q) (z := fun _ => r) (.of_forall fun _ => hp)
  have hv : (trio x.knob y.knob z.knob s (feed _ _ _ j)).Test (x.see p) (y.see q) (z.see r) := up
  exact crop (x.screen f).lo_le_hi hv h.layer h.left h.right

abbrev Spot.ballot (x : Spot o X B) (f : Flight o) (p : x.Row) :
    (x.stand f).Cuts x.knob := ⟨_, x.layer f p⟩

section
variable {n : Type} [Fintype n] [Nonempty n]
  {X Y : n → Estate C V P v K F} {s : ∀ i, Aerial.Sends (X i).air (Y i).air Z.air}


lemma ringShots (hs : ∀ i, (X i).Couple (Y i) Z (s i))
    (hf : Frame o.z Q t X Y Z s)
    (x : ∀ i, Spot o (X i) A) (y : ∀ i, Spot o (Y i) B) (z : Spot o Z (A+B))
    (j : ∀ i, (x i).watt.gain.Feeds (y i).watt.gain z.watt.gain)
    (sx : ∀ i, Shot ((x i).tray hl hh) A)
    (sy : ∀ i, Shot ((y i).tray hl hh) B)
    (sz : Shot (z.tray hl hh) (A+B))
    (hr : ∀ i, ((P₀).split v₀ (((s i).outer V).watt _ _ _ (j i))).Sees
      (sx i).focus.val (sy i).focus.val sz.focus.val) :
    ∃ (Q : Aperture ι) (px py : n → (ι → ℝ) → ℝ) (pz : (ι → ℝ) → ℝ),
      (∀ i, Print (sx i) (px i)) ∧ (∀ i, Print (sy i) (py i)) ∧ Print sz pz ∧
      PassOn Q t A B px py pz := by
  obtain ⟨f, good⟩ := Flight.exists_good o _ <|
    (z.ae_good sz.focus.val).and (eventually_all.mpr fun i =>
      ((x i).ae_good (sx i).focus.val).and ((y i).ae_good (sy i).focus.val))
  obtain ⟨pz, hz, tz⟩ := z.frameShot sz (f := f) (fun n => (good n).1)
  choose px hx tx using fun i => (x i).frameShot (sx i) (f := f) (fun n => ((good n).2 i).1)
  choose py hy ty using fun i => (y i).frameShot (sy i) (f := f) (fun n => ((good n).2 i).2)

  refine ⟨o.shape Q, px, py, pz, hx, hy, hz, ?_⟩
  intro u w a b ha hb ht hu hw
  have hu' := hu.trans interior_subset
  have hw' := hw.trans interior_subset
  have both : (o.shape Q).packet (u+w) (a+b) ⊆ simplex 1 (A+B) := by
    rw [← packetAdd _ _ _ ha.le hb.le]
    exact (add_subset_add hu' hw').trans (simplexAdd _)
  rw [← funext fun i => (tx i).cost (packetMeas _ _ _) hu',
      ← funext fun i => (ty i).cost (packetMeas _ _ _) hw',
      ← tz.cost (packetMeas _ _ _) both]
  exact span hs hf (fun i => (x i).stand f) (fun i => (y i).stand f) (z.stand f)
    (fun i => (x i).knob) (fun i => (y i).knob) z.knob (fun i => feed _ _ _ (j i))
    (fun i => (x i).ballot f (sx i).focus.val)
    (fun i => (y i).ballot f (sy i).focus.val)
    (z.ballot f sz.focus.val)
    (fun i => Spot.cross (hs i) (x i) (y i) z (j i) f (hr i)) ha hb ht hu hw

public theorem Venue.bank [TangentAPI.{u}] (hs : ∀ i, (X i).Couple (Y i) Z (s i))
    (hf : Frame o.z Q t X Y Z s) :
    BoxWindow.Bank ι (fun i => o.window (X i)) (fun i => o.window (Y i))
      (o.window Z) (fun i => (s i).outer V) t where
  pair i := o.window_pair (hs i)
  density hd hx hy hz L H hl hh a b c j := by
    constructor
    · intro i
      exact (o.window_pair (hs i) (a i) (b i) c (j i)).partner hd (hx i) (hy i) hz hl hh
    · intro A B sx sy sz hr
      exact ringShots (hl := hl) (hh := hh) hs hf
        (fun i => Spot.ticket hd (hx i) (sx i).B_pos (a i))
        (fun i => Spot.ticket hd (hy i) (sy i).B_pos (b i))
        (Spot.ticket hd hz sz.B_pos c) j sx sy sz hr

end

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
