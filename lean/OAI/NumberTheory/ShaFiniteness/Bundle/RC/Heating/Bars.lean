module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Vessel
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Build
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lift

/-!
Realize the bands as a two-sided tower.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls]
variable {X Y Z : H.Obj} {B : G.R} {D : Stage} {M : D.Motion}
variable {a b c d : ℝ}

namespace Vessel

variable (P : Vessel H B M) (h : Bar B X) (k : Bar B Y) (l : Bar B Z)

@[implicit_reducible]
def obj (a b : ℝ) : D.Obj := ⟨_, P.mark h a b⟩

def cut (a b : ℝ) (U : X.Sub) : (P.obj h a b).Cut :=
  ⟨_, (P.reads h a b).adm U⟩

theorem st_len (a b : ℝ) (U : X.Sub) :
    HasSt (U.leak (left X (b-a))) (len (P.cut h a b U)) :=
  (P.reads h a b).weight U

-- Type-ascribed q to keep goals ergonomic.
def atBand (a b : ℝ) : X.El here →+ P.obj h a b := q _ _

theorem at_surj (a b : ℝ) : Function.Surjective (P.atBand h a b) := q_surj X _

theorem at_zero (x) :
    P.atBand h a b x = 0 ↔ x ∈ₕ left X (b-a) := q_zero

theorem at_mem {U} (hu : left X (b-a) ≤ U) (x) :
    P.atBand h a b x ∈ P.cut h a b U ↔ x ∈ₕ U := q_mem hu x

def shift (s : ℝ) (ha : c ≤ a+s) (hb : d ≤ b+s) :
    P.obj h a b → P.obj h c d :=
  (P.slide h h (Hom.id X) s ha hb).choose

theorem semi_shift (s) (ha : c ≤ a+s) (hb : d ≤ b+s) :
    M.Semi s _ _ (P.shift h s ha hb) :=
  (P.slide h h (Hom.id X) s ha hb).choose_spec.1

theorem shift_at (s : ℝ) (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    P.shift h s ha hb (P.atBand h a b x) =
      P.atBand h c d (x.roll (G.ofReal (a+s-c))) :=
  by simpa only [Hom.id_apply] using! (P.slide h h (Hom.id X) s ha hb).choose_spec.2 x

def trim (ha : c ≤ a) (hb : d ≤ b) : P.obj h a b ⟶ₒ P.obj h c d :=
  ⟨_, M.zero.mp (P.semi_shift h 0 (by simpa using ha) (by simpa using hb))⟩

theorem trim_at (ha : c ≤ a) (hb : d ≤ b) (x) :
    P.trim h ha hb (P.atBand h a b x) = P.atBand h c d (x.roll (G.ofReal (a-c))) := by
  simpa only [add_zero] using! P.shift_at h 0 (a := a) (b := b) (c := c) (d := d)
    (by simpa using ha) (by simpa using hb) x

theorem cap_at (hb : d ≤ b) (x) :
    P.trim h le_rfl hb (P.atBand h a b x) = P.atBand h a d x := by
  rw [trim_at, sub_self, St.cast_zero, HX.Obj.El.roll_zero]

open Stage.Obj in
@[implicit_reducible]
def bars : Tower.Bars M where
  bar := P.obj h
  trim := P.trim h
  trim_self {a b} x := by
    obtain ⟨x, rfl⟩ := P.at_surj h a b x
    rw [cap_at]
  inj {a b c} ha := by
    rw [← Stage.Obj.Hom.ker_eq_bot]
    ext x
    obtain ⟨x, rfl⟩ := P.at_surj h a b x
    rw [Stage.Obj.Hom.mem_ker, trim_at, at_zero, Cut.mem_bot, at_zero,
      ← HX.Obj.Sub.mem_back, left_back P.deep h (sub_nonneg.mpr ha),
      sub_sub_sub_cancel_right]
  surj {a b d} hb x := by
    obtain ⟨x, rfl⟩ := P.at_surj h a d x
    exact ⟨_, P.cap_at h hb _⟩
  exact {a b c} hab hbc := by
    ext x
    rw [Stage.Obj.Hom.mem_range, Stage.Obj.Hom.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := P.at_surj h b c y
      rw [trim_at, cap_at, at_zero]
      exact HX.Obj.roll_mem_rollIm _ _
    · obtain ⟨x, rfl⟩ := P.at_surj h a c x
      rw [cap_at, at_zero, left, HX.Obj.mem_rollIm]
      rintro ⟨x, rfl⟩
      exact ⟨_, P.trim_at h hab le_rfl x⟩
  shift s := P.shift h s
  semi_shift s := P.semi_shift h s
  shift_zero _ _ _ := rfl
  shift_shift s t {a b c d e f} ha hb hc hd x := by
    obtain ⟨x, rfl⟩ := P.at_surj h a b x
    rw [shift_at, shift_at, shift_at, HX.Obj.El.roll_roll _
      (cast_nn (sub_nonneg.mpr ha)) (cast_nn (sub_nonneg.mpr hc)),
      ← St.cast_add, show a+s-c+(c+t-e) = a+(s+t)-e by abel]

@[implicit_reducible]
def tower : Tower M := (P.bars h).tower

/-- z agrees in band (a, b) with pin x. -/
def Near (a b : ℝ) (z : P.tower h) (x : X.El here) : Prop :=
  ∃ hz : z ∈ (P.tower h).suf a, (P.tower h).see a b ⟨z, hz⟩ = P.atBand h a b x

theorem near_pin (a b) (x) : ∃ z, P.Near h a b z x := by
  obtain ⟨z, e⟩ := (P.tower h).surj a b (P.atBand h a b x)
  exact ⟨z, z.property, e⟩

theorem near_of_mem {z} (hz : z ∈ (P.tower h).suf a) (b) :
    ∃ x, P.Near h a b z x := by
  obtain ⟨x, e⟩ := P.at_surj h a b ((P.tower h).see a b ⟨z, hz⟩)
  exact ⟨x, hz, e.symm⟩

namespace Near

variable {P h} {z z' : P.tower h} {x x' : X.El here}

theorem mem (hz : P.Near h a b z x) : z ∈ (P.tower h).suf a := hz.choose

theorem close (hz : P.Near h a b z x) (hz' : P.Near h a b z' x) :
    z - z' ∈ (P.tower h).suf b :=
  ((P.tower h).see_eq_see ..).mp (hz.choose_spec.trans hz'.choose_spec.symm)

theorem add (hz : P.Near h a b z x) (hz' : P.Near h a b z' x') :
    P.Near h a b (z + z') (x + x') := by
  refine ⟨add_mem hz.mem hz'.mem, ?_⟩
  rw [map_add, ← hz.choose_spec, ← hz'.choose_spec, ← map_add]
  rfl

theorem sub (hz : P.Near h a b z x) (hz' : P.Near h a b z' x') :
    P.Near h a b (z - z') (x - x') := by
  refine ⟨sub_mem hz.mem hz'.mem, ?_⟩
  rw [map_sub, ← hz.choose_spec, ← hz'.choose_spec, ← map_sub]
  rfl

theorem cap (hz : P.Near h a b z x) (hb : d ≤ b) :
    P.Near h a d z x := by
  refine ⟨hz.mem, (((P.bars h).witness.trim le_rfl hb ⟨z, hz.mem⟩)).symm.trans ?_⟩
  exact (congrArg _ hz.choose_spec).trans (P.cap_at h hb _)

/-- Positive shift within one band. -/
theorem roll (hz : P.Near h a b z x) (hd : 0 ≤ d) :
    P.Near h a b ((P.tower h).roll d z) (x.roll (G.ofReal d)) := by
  have ha : a ≤ a+d := by simpa
  have hb : b ≤ b+d := by simpa
  refine ⟨(P.tower h).anti ha ((P.tower h).roll_mem d hz.mem),
    ((P.bars h).witness.shift d ha hb ⟨z, hz.mem⟩).symm.trans ?_⟩
  exact (congrArg _ hz.choose_spec).trans (by simpa using! P.shift_at h d ha hb x)

end OAI.NumberTheory.ShaFiniteness.RC.Heating.Vessel.Near
