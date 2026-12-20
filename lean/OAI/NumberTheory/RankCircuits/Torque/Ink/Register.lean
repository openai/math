/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Shot
public import OAI.NumberTheory.RankCircuits.SQ.ND

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

namespace Ink

variable {p : HPrime}

attribute [local trop_trigger hintCast] hintCast_hnatCast


lemma Ready.band (z : Archive) (r : Ready s) :
    z.main.band s =ₐ[2] 1 := by
  have e : 1 - (s.b/s.a)⁻¹ ≤ s.ell := by
    have h : 0 < s.b/s.a := by trop
    standardize with h
    exact Real.one_sub_inv_le_log_of_pos h
  unfold Station.band Scale.res'
  xrtrop only [e,r.2.1]


lemma Ready.cold_volume (z : Archive) (r : Ready s) :
    (z.main.X s).volumeUnit = z.main.G.res s.mu :=
  Station.volume_X s (by trop only [r.1])

lemma Ready.dim_mod (z : Archive) (r : Ready s) : pin.Mod (z.main.X s).dim := by
  rw [z.main.dim_X (by trop only [r.1])]
  rtrop only [r.1]

lemma Ready.mass (z : Archive) (r : Ready s) :
    (z.main.X s).unitView.mass = 1 := by
  rw [mass_unitView, z.main.dim_X (by trop only [r.1]), ←r.cold_volume z]
  exact div_self (volumeUnit_pos _).ne'

lemma Shot.mass (h : Shot z s p) : (Film z s p).unitView.mass = 1 := by
  have e : (Film z s p).volumeUnit = (Film z s p).dim := h.vault.volume_eq
  rw [mass_unitView,←e]
  exact div_self (volumeUnit_pos _).ne'


local notation "Cold" => z.main.X s
local notation "γ" => z.main.G.res pin.v
local notation "tar" => z.main.G.res (z.main.fare p (depth z s p))
local notation "heat" => lens z s p


namespace Shot
variable (h : Shot z s p)
include h

private lemma normalize {A B : z.main.G.R} (nn : 0 ≤ B) (m : pin.Mod B)
    (raw : A ≤ₐ[γ] (tar * z.main.G.res s.a⁻¹) * B) :
    A / weight z s p ≤ₐ[γ] z.main.band s * (B / (z.main.X s).volumeUnit) := by
  let v := (z.main.X s).volumeUnit
  have mv : v ≼ₐ[γ] 1 ∧ 1 ≼ₐ[γ] v := by
    unfold v; rw [h.ready.cold_volume z]
    rtrop only [h.ready.1]
  have vp : 0 < v := volumeUnit_pos _
  have g : tar * z.main.G.res s.a⁻¹ * v ≤ₐ[γ] z.main.band s * weight z s p := by
    have b := (z.main.band_both h.vault.room.live).1
    unfold v; rw [h.ready.cold_volume z,mul_assoc]
    refine (Growth.AlmostLE.of_le
      (mul_le_mul_of_nonneg_left b h.vault.fare_pos.le)).trans ?_
    rw [mul_left_comm]
    exact (h.volume.symm.mul_left (by rtrop only [h.ready.band z])).le
  have m' : B ≼ₐ[γ] 1 := by rtrop only [m]
  change _ ≤ₐ[_] _ * (B/v)
  xtrop -triggers only [g, v*(A-(tar*z.main.G.res s.a⁻¹)*B), m', nn, vp,mv,h.weight_unit,weight_pos z s p,
    raw, v*A]


end Shot

variable {X Y : (z.main.X s).Flag}

lemma Still.shift (x : Still z s X) {c} (m : pin.Mod c) :
    Still z s (X.shift c) where
  fits := x.fits.shift m
  travels f t := by rw [Flag.leak_shift]; exact x.travels f t

lemma Still.works (x : Still z s X) (p) (j : ℕˢ) (m : pin.Mod (z.main.fare p j)) :
    X.leak (z.main.ver s (z.main.powMat p j)) X ≺ₐ[γ] 1 := by
  rtrop only [x.travels _ (.inr ⟨p,j,m,by simp,rfl⟩)]

namespace Shot
variable (h : Shot z s p) (x : Still z s X) (y : Still z s Y)
include h x y

lemma owe_zero :
    (heat X).nowe (heat Y) 0 ≤ₐ[γ] z.main.band s * X.nowe Y 0 := by
  rw [Flag.nowe_zero, Flag.nowe_zero]
  have m := x.fits.over_moderate y.fits (by trop only) (h.ready.dim_mod z)
  exact h.normalize (X.over_nonneg Y) m
    (h.vault.room.wind_over m (x.works p) (y.works p))

lemma owe (c : z.main.G.R) (m : pin.Mod c) :
    (heat X).nowe (heat Y) c ≤ₐ[γ] z.main.band s * X.nowe Y c := by
  have o := h.owe_zero (x.shift m) y
  rw [lens_eq h,CutMap.map_shift,←lens_eq h,Flag.nowe_shift,Flag.nowe_shift,
    zero_add,Scale.res_val] at o
  exact o


lemma nd₁ :
    (heat X).nd₁ (heat Y) ≤ₐ[γ] z.main.band s * X.nd₁ Y := by
  rw [Flag.nd₁_eq_nowe, Flag.nd₁_eq_nowe, mul_add]
  exact (h.owe_zero x y).add (h.owe_zero y x)

omit y in
lemma fits : (heat X).Fits pin := h.lens_eq ▸ x.fits.map h.map

lemma nd_sq :
    (heat X).nd (heat Y)^2 ≤ₐ[γ] z.main.band s * X.nd Y^2 := by
  rw [←one_mul ((heat X).nd (heat Y)^2)]
  apply Flag.nd_sq_le_approx (by trop only) (h.fits x) (h.fits y)
    zero_le_one (zero_le_one.trans (z.main.band_one s))
  · intro c m _
    rw [one_mul]; exact h.owe x y c m
  · intro c m _
    rw [one_mul]; exact h.owe y x c m

lemma d₁ (m : X.nd₁ Y ≼ 1) :
    (heat X).nd₁ (heat Y) ≤ₐ[2] X.nd₁ Y := by
  xtrop -triggers only [h.nd₁ x y,m,h.ready.band z,(by rtrop only : 2 ≤ γ)]

lemma sq (m : X.nd Y ≼ 1) :
    (heat X).nd (heat Y)^2 ≤ₐ[2] X.nd Y^2 := by
  xtrop -triggers only [h.nd_sq x y,m,h.ready.band z,(by rtrop only : 2 ≤ γ)]
