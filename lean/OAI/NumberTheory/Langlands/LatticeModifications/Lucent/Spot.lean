module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Lobby

/-!
# Spectral stands over year-powered terms
-/

@[expose] public section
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

/-- A stand for each flight, at a single positive aperture. -/
structure Spot (o : Venue K) (X : Estate C V P v K F) (B : ℝ) where
  hd : 0 < Fintype.card ι
  warm : 0 < (o.window X).density
  pos : 0 < B
  watt : X.watt
  stand (f : Flight o) : Stand f X B

namespace Spot

def ticket [TangentAPI.{u}] (hd : 0 < Fintype.card ι) (hw : 0 < (o.window X).density)
    (pos : 0 < B) (a : X.watt) : Spot o X B :=
  ⟨hd, hw, pos, a, fun f => Stand.ticket f hd hw pos⟩

variable (x : Spot o X B)

include x in
lemma price : 0 < X.coeff := (o.positive X).mp x.warm

abbrev base := x.watt.target
abbrev knob : X.Switch := tower x.watt
abbrev Row := (P₀).Pic v₀ x.base
abbrev obj := (P₁).base v₁ (x.base.outer W)
abbrev angle := (P₁).shutter v₁ (x.base.outer W)

abbrev lift (g : T → x.Row) : Sb x.obj := Sky.rise P₀ v₀ x.base g
abbrev see (g : x.Row) : Sb x.obj := x.lift (fun _ => g)

abbrev flag := (o.window X).flags x.watt

lemma rate (p) : (x.flag.shaft p).rate = X.coeff * simplexVol o.z p := o.rate X x.hd p

def live (z : ι → ℝ) (p : ℝ) : x.Row :=
  (X.cord x.watt).record (X.chart 0 z p)


lemma lines : Outline (wing K) x.live := by
  let c := X.cord x.watt
  have d := X.clear.outline 0
  refine { zero := ?_, lowerD := ?_, anti := ?_, gate := ?_ }
  · intro _ h
    rw [live, d.zero h]
    exact c.record_bot
  · intro _ h _ _ k
    rw [live, live, ← d.lowerD h _ k]
    exact (c.record_lower ..).symm
  · intro _ _ h k l _
    exact (c.record_le ..).mpr (d.anti h k l _)
  · intro g
    constructor
    · intro z p t h ht ht' hz
      exact le_trans ((c.record_le ..).mpr (d.radial h ht ht' _)) hz
    · intro z z' p q a b h h' hz hz' ha hb he
      exact le_trans ((c.record_le ..).mpr (d.chord h h' p q ha hb he))
        ((c.record_sup ..).trans_le (sup_le hz hz'))

lemma fits {p t} (ht : 0 < t) : x.live (t • o.z) (t*p) ≤ x.flag.cut p (t*p) :=
  ((X.cord x.watt).record_le ..).mpr ((o.fits X ht le_rfl).le
    ((X.clear.outline 0).killed (o.ray ht) _))

variable (f : Flight o)

def raw (u : ι → ℝ) (p : ℝ) (i : T) :=
  x.live (f.y i + e.η i • u) (f.b B i + e.η i * p)

abbrev spectrum : Spectrum x.angle ι := (x.stand f).lit x.knob
abbrev screen : Screen ι x.obj := (x.stand f).screen x.knob

lemma plane (u p) : (x.spectrum f).plane u p = x.lift (x.raw f u p) := by
  change ((P₁).cord v₁ x.knob).play ((x.stand f).spectrum.plane _ _) = _

  rw [(x.stand f).plane]
  exact play_rise P₀ v₀ x.watt _

lemma dome : Dome (x.spectrum f) o B X.coeff := (x.stand f).shows x.knob
lemma mask (s) : (x.screen f).mask s = (x.spectrum f).mask (o.canvas ⁻¹' s) := rfl
lemma lo : (x.screen f).lo = (x.spectrum f).plane 0 0 := (x.dome f).lo
lemma hi : (x.screen f).hi = (x.spectrum f).plane 0 1 := (x.dome f).hi

lemma tight : (x.angle.op 1).push (x.screen f).hi = (x.screen f).lo := by
  rw [hi, lo, (x.spectrum f).push_plane _ _ zero_le_one, sub_self]

lemma raw_const (p i) :
    x.raw f 0 p i = x.live (f.y i) (f.b B i + e.η i * p) := by
  rw [raw, smul_zero, add_zero]

lemma raw_mono (i) : x.raw f 0 0 i ≤ x.raw f 0 1 i := by
  rw [raw_const, raw_const, mul_zero, mul_one]
  exact x.lines.mono (o.valid.toWing (f.mem _)) (by linarith [e.pos i])

lemma raw_shift (i) : lower (e.η i) (x.raw f 0 1 i) = x.raw f 0 0 i := by
  rw [raw_const, raw_const, Flight.y, x.lines.lowerD (o.valid.toWing (f.mem _)) _ (e.pos _).le,
    mul_one, add_sub_cancel_right, mul_zero, add_zero]


lemma roll_mem (p : ℝ) : ∀ᶠ i in W.f, x.raw f 0 p i ≤ x.flag.cut B (e.s i) := by
  filter_upwards [f.b_bound x.pos p, spare B] with i hi h
  rw [raw_const]
  exact (x.lines.anti (o.ray (r_pos _)) (o.valid.toWing (f.mem _)) (f.lower _) _).trans
    ((x.lines.mono (o.ray (r_pos _)) hi).trans
      ((x.fits (r_pos _)).trans (x.flag.mono_cut le_rfl h)))

lemma eventually_mem (p : ℝ) {H} (hh : 0 < H) :
    ∀ᶠ i in W.f, x.raw f 0 p i ≤ x.flag.cut B H := by
  filter_upwards [x.roll_mem f p, e.zero.eventually (ge_mem_nhds hh)] with i hi h
  exact hi.trans (x.flag.mono_cut le_rfl h)

abbrev rolling : Mor x.obj x.obj := by
  let r := Sky.roll (C := fun ji : J × I => C ji.2) P₀ v₀ (x.base.outer W)
  exact r

lemma rolls : x.rolling.push (x.screen f).hi = ⊥ := by
  rw [hi, plane, lift, rolling, rise_roll, ← le_bot_iff]
  refine le_trans ?_ (rise_bot P₀ v₀ x.base).le
  apply rise_mono
  filter_upwards [x.roll_mem f 1] with i hi
  exact (lower_mono _ hi).trans ((x.flag.shaft B).killed _).le

lemma upper {H} (hh : 0 < H) : (x.screen f).hi ≤ x.see (x.flag.cut B H) := by
  rw [hi, plane]
  exact rise_mono P₀ v₀ x.base (x.eventually_mem f 1 hh)

/-- Layer image of a year cut. -/
def image (g : x.Row) := ((x.screen f).lo ⊔ x.see g) ⊓ (x.screen f).hi


lemma layer (g) : x.image f g ∈ (x.stand f).Cuts x.knob :=
  ⟨le_inf le_sup_left (x.screen f).lo_le_hi, inf_le_right⟩

lemma image_mono : Monotone (x.image f) := fun _ _ h =>
  inf_le_inf (sup_le_sup le_rfl (rise_mono P₀ v₀ x.base (.of_forall fun _ => h))) le_rfl

def input (g : x.Row) (i : T) :=
  (x.raw f 0 0 i ⊔ g) ⊓ x.raw f 0 1 i

lemma image_input (g) : x.image f g = x.lift (x.input f g) := by
  rw [image, lo, hi, plane, plane]
  simp only [see, lift, ← rise_sup, ← rise_inf]
  rfl

lemma input_gap (g i) :
    gap (x.input f g i) (x.raw f 0 0 i) ≤ clip g ⊥ (e.η i) := by
  let y := x.raw f 0 0 i
  have h : lower (e.η i) (x.input f g i) ≤ y :=
    (lower_mono _ inf_le_right).trans (x.raw_shift f i).le
  calc
    _ = clip (x.input f g i) y (e.η i) := by rw [clip_eq_gap, sup_eq_right.mpr h]
    _ ≤ clip (y ⊔ g) y (e.η i) := clip_mono_left inf_le_left _ _
    _ ≤ _ := by rw [sup_comm, clip_sup_self]; exact clip_anti_right bot_le _ _


lemma tail {g : x.Row} {b} (h : TailLE g ⊥ b) :
    (elen _).eGap (x.image f g) (x.screen f).lo ≤ ENNReal.ofReal b := by
  rw [image_input, lo, plane]
  refine le_of_tendsto' (rise_eGap P₀ v₀ x.base (x.input f g) (x.raw f 0 0)) ?_
  intro i
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (e.pos _)).mpr ?_)
  rw [mul_comm]
  exact (x.input_gap f g i).trans (h _ (e.pos _))

end Spot

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
