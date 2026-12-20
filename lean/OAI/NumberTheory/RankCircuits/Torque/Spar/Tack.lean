/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Margin
public import OAI.NumberTheory.RankCircuits.Pas.PFSeam
public import OAI.NumberTheory.RankCircuits.Assembly.Girder

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {k l : Steps z} {x y w : Paint z.Spect}


/-- mast phases of bounded angle. -/
structure Rig (F : Cab z) (s : Slot) (k : Steps z) : Prop where
  good : s.Good gS
  small (i) : phase s.a (k i) ≼ 1
  free : hpFree F.air.home k

/-- displacement of bounded angle. -/
structure Breeze (F : Cab z) (s : Slot) (x : Paint z.Spect) : Prop where
  good : s.Good gS
  small (i) : x i ≼ hsqrt s.a
  free : hpFree F.air.home x

abbrev puff (F : Cab z) (s : Slot) (x : Paint z.Spect) :=
  F.torch.swing s F.air.home x

def tack (F : Cab z) (s : Slot) (q : HParam) (k : Steps z) (x : Paint z.Spect) :=
  F.torch.mast s k • puff F s x • F.lamp s q

@[legal] lemma legal_tack (F : Cab z) : Legal (tack F) := by unfold tack; legal


section
omit [PlaceAPI]
lemma phase_add (a : ℝˢ) (i j : ℤˢ) :
    phase a (i+j) = phase a i + phase a j := by unfold phase; push_cast; ring
lemma phase_sub (a : ℝˢ) (i j : ℤˢ) :
    phase a (i-j) = phase a i - phase a j := by unfold phase; push_cast; ring

lemma Ready.good (r : Ready s) : s.Good gS := by xtrop only [r.1]

lemma live (h : s.Good gS) : z.main.Live s := by xtrop only [h]

end

attribute [local trop_unfold] phase

lemma Rig.load (h : Rig F s k) : LoadsRaw k := by
  intro i; xtrop only [h.small i,h.good]

lemma Rig.zero (F : Cab z) (h : s.Good gS) : Rig F s 0 :=
  ⟨h,fun _ => by simp [phase]; xtrop,by standardize; intro; intros; rfl⟩

lemma Rig.const (F : Cab z) (h : s.Good gS) {i} (hi : phase s.a i ≼ 1) :
    Rig F s (iconst _ i) :=
  ⟨h,fun _ => by rw [iconst_apply]; exact hi, by standardize; intro; intros; rfl⟩

lemma Rig.add (h : Rig F s k) (g : Rig F s l) : Rig F s (k+l) :=
  ⟨h.good,fun i => by rw [Arr.add_apply,phase_add]; xtrop only [h.small i,g.small i],
   h.free.add g.free⟩

lemma Rig.sub (h : Rig F s k) (g : Rig F s l) : Rig F s (k-l) :=
  ⟨h.good,fun i => by rw [Arr.sub_apply,phase_sub]; xtrop only [h.small i,g.small i],
   by rw [sub_eq_add_neg]; exact h.free.add g.free.neg⟩

lemma Breeze.zero (F : Cab z) (h : s.Good gS) : Breeze F s 0 :=
  ⟨h,fun _ => by simp; xtrop, by standardize; intro; intros; rfl⟩

lemma Breeze.const (F : Cab z) (h : s.Good gS) {u} (hi : u ≼ hsqrt s.a) :
    Breeze F s (iconst _ u) :=
  ⟨h,fun _ => by rw [iconst_apply]; exact hi, by standardize; intro; intros; rfl⟩

lemma Breeze.ready (h : Breeze F s x) : Pas.Ready F.air.home (tickMany x) :=
  .tick vol_volLong h.free (fun i => by xtrop only [h.small i,h.good])

lemma Breeze.caravan (h : Breeze F s x) :
    Caravan (fun r => puff F r x) (fun _ _ K => K.swing F.torch F.air.home x) :=
  .swing F.torch h.ready

lemma Breeze.mast (h : Breeze F s x) (g : Rig F s k) :
    Commute (puff F s x) (F.torch.mast s k) := by
  have t := F.torch.trio (live h.good)
  exact t.mast.move_fire t.gun_mast h.ready g.load g.free

lemma puff_zero (F : Cab z) (h : s.Good gS) : puff F s 0 = 1 := by
  have e : (0 : Paint z.Spect) = iconst _ 0 := by standardize; rfl
  rw [e]
  exact F.glide_zero (live h)


lemma tack_zero (F : Cab z) (h : s.Good gS) (q k) :
    tack F s q k 0 = F.torch.mast s k • F.lamp s q := by rw [tack,puff_zero F h,one_smul]

lemma tack_nil (F : Cab z) (h : s.Good gS) (q x) :
    tack F s q 0 x = puff F s x • F.lamp s q := by
  rw [tack,(F.torch.trio (live h)).mast_zero,one_smul]

variable {A : NSA.Obj.{0}} [HIdx A] {p : HP z.Spect A}

lemma lamp_ramp (F : Cab z) (h : s.Good gS) (n : NS q) (p : HP z.Spect A) :
    Ramp ((z.helm s).focus p) (F.lamp s q) (fun _ => F.lamp s q) :=
  (F.lamp_linen (by xtrop only [h]) n).ramp_port p

lemma puff_ramp (h : Breeze F s x) (n : NS q) (o : hpOrth F.air.home p) :
    Ramp ((z.helm s).focus p) (puff F s x • F.lamp s q)
      (fun i => puff F s (atPort p x i) • F.lamp s q) :=
  (lamp_ramp F h.good n p).smul ((F.torch.trio (live h.good)).gun.route_glide h.ready o)

lemma tack_ramp (g : Rig F s k) (h : Breeze F s x) (n : NS q) (o : hpOrth F.air.home p) :
    Ramp ((z.helm s).focus p) (tack F s q k x)
      (fun i => tack F s q (atPort p k i) (atPort p x i)) :=
  (puff_ramp h n o).smul ((F.torch.trio (live h.good)).mast.route_port g.load p)
