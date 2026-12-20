/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Radio.Slide
public import OAI.NumberTheory.RankCircuits.Pas.Motion.Retie

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096

namespace Pas

inductive Gear
  | direct
  | rollers

namespace Gear

def stride : Gear → ℤˢ
  | .direct => 1
  | .rollers => drive

def radius : Gear → ℝˢ
  | .direct => shearBase
  | .rollers => pencilWidth

def Fits (g : Gear) (n : ℤˢ) : Prop :=
  (n:ℝˢ) ≼ₐ[pasFuel] g.radius

variable {g : Gear} {n n' : ℤˢ}

lemma Fits.add (h : g.Fits n) (h' : g.Fits n') : g.Fits (n+n') := by
  unfold Fits at *
  push_cast; trop only [h,h']

lemma Fits.mul (h : g.Fits n) (h' : (n':ℝˢ) ≼ₐ[pasFuel] 1) : g.Fits (n'*n) := by
  unfold Fits at *
  push_cast; trop only [h,h']

lemma Fits.neg (h : g.Fits n) : g.Fits (-n) := by
  unfold Fits at *; push_cast; trop only [h]


lemma Fits.of_extra (h : (n:ℝˢ) ≼ₐ[pasFuel] volExtra) : g.Fits n := by
  cases g <;> dsimp only [Fits, radius] <;> trop only [h]

lemma Fits.raw (h : g.Fits n) : (n:ℝˢ) ≼ₐ[pasFuel] shearBase := by
  cases g <;> dsimp only [Fits, radius] at h <;> trop only [h]

end Gear
end Pas


namespace Assembly.Cab
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} (F : Cab z) (K : Deck z p X)

abbrev axle (i : Fin 12) := F.air.long (std i)

/-- Axis of interpolation nodes. -/
abbrev keys := F.air.wing (std 8) volExtra_dvd

lemma axle_orth {i i'} (h : i ≠ i') : hpOrth (F.axle i) (F.axle i') :=
  F.air.orth_wing (fun e => h (std_injective e))

lemma keys_axle {i} (hi : i < 8) : hpOrth F.keys (F.axle i) :=
  F.air.orth_wing (fun e => hi.ne (std_injective e.symm))

structure Ribbon (g : Gear) (k : Steps z) : Prop where
  fit i : g.Fits (k i)
  axle_free {i} : i < 8 → hpFree (F.axle i) k
  tank : hpFree F.air.tank k

def ride (g : Gear) (j : ℤ) (i : Fin 12) (k : Steps z) : X.Aut :=
  match g with
  | .direct => (K.retag (std j)).gun F.torch k
  | .rollers => K.helm.move ((K.retag (std j)).gun F.torch) (F.axle i) k


def cog (g : Gear) (j : ℤ) (i : Fin 12) (k : Steps z) : X.Aut :=
  match g with
  | .direct => 1
  | .rollers => K.helm.wheel ((K.retag (std j)).gun F.torch) (F.axle i) k


variable {F} {g : Gear} {k l : Steps z} {i i' : Fin 12}

namespace Ribbon

lemma ready (h : F.Ribbon .rollers k) (hi : i < 8) : Ready (F.axle i) k :=
  ⟨vol_volLong,h.fit,h.axle_free hi⟩

lemma stride (h : F.Ribbon g k) : LoadsRaw (g.stride • k) := by
  cases g
  · rw [Gear.stride,one_smul]; exact h.fit
  · exact (show Loads k from h.fit).driven

lemma const {b} (h : g.Fits b) : F.Ribbon g (iconst _ b) :=
  ⟨fun i => by rw [iconst_apply]; exact h,fun _ => .const ..,.const ..⟩

lemma node : F.Ribbon g (hpNode F.keys) := by
  refine ⟨?_,fun hi => (F.keys_axle hi).symm.node,(F.air.orth_tank_wing ..).node⟩
  cases g
  · exact (vol_volExtra.node F.keys).raw
  · exact vol_volExtra.node F.keys

lemma add (h : F.Ribbon g k) (h' : F.Ribbon g l) : F.Ribbon g (k+l) :=
  ⟨fun i => by rw [show (k+l) i = k i + l i by standardize; rfl]
               exact (h.fit i).add (h'.fit i),
   fun hi => (h.axle_free hi).add (h'.axle_free hi), h.tank.add h'.tank⟩


lemma smul (h : F.Ribbon g k) {b : ℤˢ} (hb : (b:ℝˢ) ≼ₐ[pasFuel] 1) :
    F.Ribbon g (b • k) := by
  refine ⟨fun i => ?_, fun hi => (h.axle_free hi).smul _, h.tank.smul _⟩
  rw [show (b • k) i = b * k i by standardize; rw [Pi.smul_apply,smul_eq_mul]]
  exact (h.fit _).mul hb

end Ribbon

local notation "dg(" j ")" => Deck.gun F.torch (K.retag (std j))

lemma tag_amity (j j' : ℤ) : dg(j).Amity dg(j') := fun _ _ _ _ => K.gun_comm ..

lemma Ribbon.ride_comm (h : F.Ribbon g k) (h' : F.Ribbon g l) (hi : i < 8) (hi' : i' < 8)
    {j j'} (e : j=j' ∨ i≠i') : Commute (F.ride K g j i k) (F.ride K g j' i' l) := by
  cases g
  · exact K.gun_comm ..
  by_cases q : i=i'
  · subst i'
    have s := e.resolve_right (not_not.mpr rfl)
    subst j'
    exact (K.retag_tuned ..).move_comm_self (h.ready hi) (h'.ready hi)
  exact (K.retag_tuned ..).move_comm (K.retag_tuned ..) (tag_amity K j j')
    (h.ready hi) (h'.ready hi') (F.axle_orth q) (h'.axle_free hi) (h.axle_free hi')


lemma ride_zero (F : Cab z) (g j i) : F.ride K g j i 0 = 1 := by
  cases g
  · exact ((K.retag _).trio _).gun_zero
  · have t := (K.retag (std j)).trio F.torch
    rw [K.retag_helm] at t
    exact t.move_zero _

lemma Ribbon.cog_mul (h : F.Ribbon g k) (j) (hi : i < 8) :
    F.cog K g j i k * dg(j) (g.stride • k) = F.ride K g j i k := by
  cases g
  · rw [Gear.stride,one_smul,cog,one_mul]; rfl
  · exact ((K.retag_tuned ..).move_rev (h.ready hi)).symm

lemma Ribbon.cross (h : F.Ribbon g k) (h' : F.Ribbon g l) (j) (hi : i < 8) (j') :
    Commute (F.cog K g j i k) (dg(j') (g.stride • l)) := by
  cases g
  · exact Commute.one_left _
  · exact (K.retag_tuned ..).wheel_fire (tag_amity K j j')
      (h.ready hi) h'.stride ((h'.axle_free hi).smul _)


lemma ride_route (h : F.Ribbon g k) (j) (hi : i < 8) :
    Route (K.helm.focus F.keys) (F.ride K g j i k)
      (fun n => F.ride K g j i (atPort F.keys k n)) := by
  cases g
  · exact (K.retag_tuned ..).route_port h.fit F.keys
  · exact (K.retag_tuned ..).route_move (h.ready hi) (F.keys_axle hi).symm

lemma draft_cog (F : Cab z) (g j) (hi : i < 8) {b} (hb : g.Fits b)
    {d : ℤˢ} (hd : (d:ℝˢ) ≼ₐ[pasFuel] 1) :
    Draft (K.helm.shift F.keys (iconst _ b))
      (F.cog K g j i (d • hpNode F.keys))
      (F.cog K g j i (d • (hpNode F.keys + iconst _ b))) := by
  cases g
  · exact Draft.comm (Commute.one_right _)
  · exact (K.retag_tuned ..).draft_wheel_mul (by trop)
      (F.keys_axle hi) le_rfl hb.raw d hd


variable {K} (B : Boiler F K)

lemma Boiler.ride_add (h : F.Ribbon g k) (h' : F.Ribbon g l) (j) (hi : i < 8) :
    Mist 2 ((F.ride K g j i k * F.ride K g j i l) • B.steam)
      (F.ride K g j i (k+l) • B.steam) := by
  have u := B.skid_tag (std j)
  cases g
  · exact (u.slip h.fit h'.fit).mono (by trop)
  · exact (u.add (h.ready hi) (h'.ready hi)).mono (by trop)


lemma Boiler.ride_node (g j) (hi : i < 8)
    {d : ℤˢ} (hd : (d:ℝˢ) ≼ₐ[pasFuel] 1)
    (h : ∀ n : HFin volExtra,
      Mist 2 (F.ride K g j i (iconst _ (d*hval n)) • B.steam) B.steam) :
    Mist 2 (F.ride K g j i (d • hpNode F.keys) • B.steam) B.steam := by
  have : Nonempty (HFin volExtra) := by
    have p := twoSize_volExtra.pos
    standardize with p; exact ⟨⟨0,p⟩⟩
  have r := B.linen.ramp_port F.keys
  have : Testable (HFin volExtra) := by rw [testable_iff_card,hcard_hFin];trop
  apply (r.smul (ride_route K (g:=g) (.smul .node hd) j hi)).mist r (by trop)
  intro n
  rw [show atPort F.keys (d • hpNode F.keys) n = iconst _ (d*(hval n:ℤˢ)) by
    standardize; simp]
  exact h n
