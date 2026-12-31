module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sight.SightOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Actual lens realization

Each abstract lens maps as a faithful beam to the lens visor in a
setup, given exposure at the setting. In particular this is used for
crop maps and for nesting.

* `Reel` packages data and properties.
* `reel` gives existence.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp

open ArithmeticIntersections

variable {R : Arith} {K : Sky} {S : Static} {F : Surface K S}
variable {k : Seat R K} {M : MountOp S R} {D : LowDeck k M F}
variable {X Y : Shape K} {d : Shot} {w t : ℝ}
variable (T : k.SetUp M w d.p (-t) 0)

local notation "V" => T.lensVisor X.thick Y.thick

/-- Playback of an abstract lens. -/
structure Reel (h : d.Setting k .low X Y w t) (hs : F.SlotLaw) (hd : D.Good) where
  play : Beam (F.lens d X Y).screen (V).screen
  exact_play : play.Exact
  size : T.size (V) = d.area X Y
  rk_play {A} (z : (F.lens d X Y).screen.Cut A) : rk (play.cut z) = rk z
  left {A} (x : (F.slot X).Cut A) :
    play.cut ((F.left d X Y).cut x) = (T.input hs hd h.broad_left («V» := V) inf_le_left).cut x
  right {A} (y : (F.slot Y).Cut A) :
    play.cut ((F.right d X Y).cut y) = (T.input hs hd h.broad_right («V» := V) inf_le_right).cut y
  zoneL {A} (z : (F.lens d X Y).screen.Cut A) :
    k.Zoned (M.r.tile A) w d.p (-t) 0 X.thick (T.glass V (play.cut z))
  zoneR {A} (z : (F.lens d X Y).screen.Cut A) :
    k.Zoned (M.r.tile A) w d.p (-t) 0 Y.thick (T.glass V (play.cut z))

variable (h : d.Setting k .low X Y w t) (hs : F.SlotLaw) (hd : D.Good)

namespace Make

variable {A : Alphabet} (I : D.Image d X Y w t A)
variable (hr : (F.lens d X Y).screen.rank = 1 ↔ 0 < d.area X Y)

theorem top : I.cut ⊤ = T.frame V A := by rw [I.cut_top, T.frame_lens]

include I hr in
theorem size : T.size V = d.area X Y := by
  rw [← T.rk_frame V A, ← top T I, I.rk_cut, Rack.rk_top]
  rcases (d.area_nonneg X Y).eq_or_lt with e | e
  · rw [← e, zero_mul]
  · rw [hr.mpr e, mul_one]

def cut (z : (F.lens d X Y).screen.Cut A) : (V).screen.Cut A :=
  T.unGlass V (I.cut z) (inf_eq_left.mp (by rw [← top T I, ← I.cut_inf, inf_top_eq]))

theorem glass (z) : T.glass V (cut T I z) = I.cut z := T.glass_unGlass ..

theorem cut_inf (z z') : cut T I (z ⊓ z') = cut T I z ⊓ cut T I z' := by
  apply T.glass_injective; rw [glass, T.glass_inf, glass, glass, I.cut_inf]

theorem left (x) : cut T I ((F.left d X Y).cut x) =
    (T.input hs hd h.broad_left («V» := V) inf_le_left).cut x := by
  apply T.glass_injective; erw [glass, I.cut_left, T.glass_input, top T I]; exact inf_comm ..

theorem right (y) : cut T I ((F.right d X Y).cut y) =
    (T.input hs hd h.broad_right («V» := V) inf_le_right).cut y := by
  apply T.glass_injective; erw [glass, I.cut_right, T.glass_input, top T I]; exact inf_comm ..

include hr in
theorem rk_cut (z) : rk (cut T I z) = rk z := by
  by_cases e : 0 < d.area X Y
  · apply mul_left_cancel₀ e.ne'
    rw [← I.rk_cut, ← glass T I, T.rk_glass, size T I hr]
  have h0 := (F.lens d X Y).screen.rank_spec.resolve_right (mt hr.mp e)
  have v0 := (V).screen.rank_spec.resolve_right (mt (T.size_pos V).mp (by rwa [size T I hr]))
  rw [(V).screen.trivial_cut v0 (cut T I z), (F.lens d X Y).screen.trivial_cut h0 z,
    Rack.rk_top, Rack.rk_top, v0, h0]

def lip : RankLip ((F.lens d X Y).screen.Cut A) ((V).screen.Cut A) where
  toFun := cut T I
  monotone _ _ e := inf_eq_left.mp (by rw [← cut_inf, inf_eq_left.mpr e])
  map_bot := T.glass_injective V (by rw [glass, I.cut_bot, T.glass_bot])
  map_top := T.glass_injective V (by rw [glass, top T I, T.glass_top])
  bound := ⟨1, zero_le_one, fun _ _ _ => by rw [one_mul, rk_cut T I hr, rk_cut T I hr]⟩

theorem exact_lip : (lip T I hr).Exact where
  inf := cut_inf T I
  sup z z' := by
    change cut T I _ = cut T I z ⊔ cut T I z'
    apply T.glass_injective
    rw [glass, T.glass_sup, glass, glass, I.cut_sup]

end Make

theorem reel (he : D.Exposed) : Nonempty (T.Reel h hs hd) := by
  let I A := (he.image h A).some
  have hr := he.lens_rank h.aims
  have glue := Sight.Generates.glue (he.generates d X Y)
    (T.input hs hd h.broad_left («V» := V) inf_le_left)
    (T.input hs hd h.broad_right («V» := V) inf_le_right)
    (fun A => Make.lip T (I A) hr) (fun A => Make.exact_lip T (I A) hr)
    (fun {_} => Make.left T h hs hd _) (fun {_} => Make.right T h hs hd _)
  have glass {A} (z) : T.glass V (glue.toBeam.cut z) = (I A).cut z := Make.glass T (I A) _
  exact ⟨{
    play := glue.toBeam
    exact_play := glue.exact
    size := Make.size T (I finiteKit.unit) hr
    rk_play {_} := Make.rk_cut T _ hr
    left {_} := Make.left T h hs hd _
    right {_} := Make.right T h hs hd _
    zoneL {A} z := by rw [glass]; exact (I A).zoned_left z
    zoneR {A} z := by rw [glass]; exact (I A).zoned_right z
  }⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp
