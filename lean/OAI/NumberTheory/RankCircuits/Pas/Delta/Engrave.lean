/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Convex
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Spill
public import OAI.NumberTheory.RankCircuits.Assembly.Maps
public import OAI.NumberTheory.RankCircuits.WFlags.Home

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Pas
set_option synthInstance.maxSize 4096

section
variable (z : Station) (s : Slot) (p : HPrime) (i : ℕˢ)

/-- Flag VL projection. -/
def engrave (X : (z.X s).Flag) : (z.vault s p i).Flag :=
  (z.vl_surjective s p i).push (z.dyHome s p .canon X)

@[legal] lemma legal_engrave : Legal z.engrave := by unfold engrave; legal

variable {p}
def etching (hp : z.Has p) : CutMap (z.X s) (z.vault s p i) :=
  ⟨z.etch s p i,z.etch_mono s i hp,z.etch_bot s i hp,z.etch_top s i hp, by legal⟩

@[legal] lemma legal_etching : Legal (@etching z) := by unfold etching; legal

lemma cut_engrave (hp : z.Has p) (X : (z.X s).Flag) (t) :
    (z.engrave s p i X).cut t = z.etch s p i (X.cut t) := by
  rw [engrave,Hom.Surjective.cut_push,z.cut_dyHome _ hp,etch]

lemma engrave_eq (hp : z.Has p) : z.engrave s p i = (z.etching s i hp).map := by
  funext; ext1 t; exact z.cut_engrave s i hp _ t


lemma engrave_fits (hp : z.Has p) {X : (z.X s).Flag} {g} (hx : X.Fits g) :
    (z.engrave s p i X).Fits g := by
  rw [z.engrave_eq s i hp]
  exact hx.map _

end

section
variable {z : Station} {s : Slot}

/-- Fit and stable at every cut. -/
structure SheetStable (g : Scale) (X : (z.X s).Flag) : Prop where
  fits : X.Fits g
  stable (t : ℝˢ) : z.Stable s g (X.cut t)
end

/-- Solid room for normalized estimates. Fare appreciable; slot good. -/
@[trop_unfold] def Vaulted (z : Station) (g : Scale) (s : Slot) (p : HPrime) (i : ℕˢ) :=
  z.Room g s p i ∧ s.Good g ∧ 1 ≼ₐ[g.v] z.fare p i

/-- Band width ratio. -/
@[trop_unfold] def band (z : Station) (s : Slot) : z.G.R :=
  z.G.res' (s.b / s.a) (by trop)


section
@[legal] lemma legal_band (z : Station) : Legal z.band := by unfold band; legal

lemma band_one (z : Station) (s : Slot) : 1 ≤ z.band s := by
  have a : 1 ≤ s.b / s.a := (le_div_iff₀ s.a_pos).mpr (by rw [one_mul]; exact s.lt.le)
  unfold band Scale.res'; rtrop

end

namespace Vaulted
attribute [local trop_trigger hintCast] hintCast_hnatCast

variable {z : Station} {g : Scale} {s : Slot} {p : HPrime} {i j : ℕˢ}
    (h : z.Vaulted g s p i)
local notation "γ" => z.G.res g.v
local notation "τ(" i ")" => z.G.res (z.fare p (i : ℕˢ))

include h

section

lemma room : z.Room g s p i := h.1
lemma good : s.Good g := h.2.1
lemma hp : z.Has p := h.room.hp

lemma fare_pos : 0 < τ(i) := by rtrop
lemma fare_mod : τ(i) ≼ₐ[γ] 1 := by rtrop
lemma fare_large : 1 ≼ₐ[γ] τ(i) := by rtrop


end

local notation "V(" i ")" => z.vault s p i

private lemma dim_est :
    (V(i)).dim =ₐ[γ] τ(i) * z.G.res s.nu ∧
    (V(i)).dim ≼ₐ[γ] 1 ∧ 1 ≼ₐ[γ] (V(i)).dim := by
  have k := h.room.dim_vault
  refine ⟨k,?_⟩
  rtrop only [h,k]

lemma volume_eq : (V(i)).volumeUnit = (V(i)).dim := by
  apply volumeUnit_eq
  rtrop only [h,h.dim_est,(V(i)).dim_nonneg]

lemma volume : (V(i)).volumeUnit =ₐ[γ] τ(i) * z.G.res s.nu := by rw [h.volume_eq]; exact h.dim_est.1
lemma volume_mod : (V(i)).volumeUnit ≼ₐ[γ] 1 := by rw [h.volume_eq]; exact h.dim_est.2.1
lemma volume_large : 1 ≼ₐ[γ] (V(i)).volumeUnit := by rw [h.volume_eq]; exact h.dim_est.2.2


variable {X Y : (z.X s).Flag}

local notation "enc" => z.engrave s p

lemma toward (hx : SheetStable g X) (hy : SheetStable g Y)
    (k : z.Vaulted g s p j) (ij : i ≤ j) :
    Spill g 1 (enc i X) (enc i Y) (enc j X) (enc j Y) := by
  refine ⟨by trop,zero_le_one,z.engrave_fits s i h.hp hx.fits,
    z.engrave_fits s i h.hp hy.fits, fun t u _ => ?_⟩
  simp only [z.cut_engrave s _ h.hp]
  refine Spill.normalize _ _ _ _ k.fare_pos
    (by trop only [h.volume_large,k.fare_large]) ?_
    (k.room.leak_ratio ij (hx.stable _) (hy.stable _))
  rw [one_mul]
  calc
    _ =ₐ[γ] τ(i) * (τ(j) * z.G.res s.nu) := k.volume.mul_left h.fare_mod
    _ ≤ τ(j) * (τ(i) * z.G.res s.nu) := (mul_left_comm ..).le
    _ =ₐ[γ] _ := h.volume.symm.mul_left k.fare_mod


end Vaulted

variable {z : Station} {s : Slot}

lemma volume_X (s : Slot) (good : s.Good z.u) :
    (z.X s).volumeUnit = z.G.res s.mu := by
  have d := z.dim_X (s:=s) (by trop)
  rw [← d,volumeUnit_eq]
  rw [d]
  rtrop

section

lemma band_both (z : Station) (hs : z.Live s) :
    z.G.res s.a⁻¹ * z.G.res s.mu ≤ z.band s * z.G.res s.nu ∧
    z.G.res s.nu ≤ z.band s * (z.G.res s.b⁻¹ * z.G.res s.mu) := by
  obtain ⟨mx,ma,mb,m,n⟩ :
      z.G.Mod (s.b / s.a) ∧ z.G.Mod s.a⁻¹ ∧ z.G.Mod s.b⁻¹ ∧
      z.G.Mod s.mu ∧ z.G.Mod s.nu := by trop only [hs.mod]
  have e : z.band s * z.G.res s.b⁻¹ = z.G.res s.a⁻¹ := by
    unfold band Scale.res'
    rw [← Scale.res_mul mx mb]
    congr 1
    field_simp [s.a_pos.ne',s.b_pos.ne']
  have bn := zero_le_one.trans (z.band_one s)
  constructor
  · rw [← e,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ bn
    rw [← Scale.res_mul mb m,Scale.res_le_iff (mb.mul m) n,← div_eq_inv_mul]
    exact AlmostLE.of_le s.nu_bounds.1
  · rw [← mul_assoc,e,← Scale.res_mul ma m,Scale.res_le_iff n (ma.mul m),← div_eq_inv_mul]
    exact AlmostLE.of_le s.nu_bounds.2

end


lemma Vaulted.contract {g p i} (h : z.Vaulted g s p i)
    {X Y : (z.X s).Flag} (hx : SheetStable g X) (hy : SheetStable g Y) :
    Spill g (z.band s) (z.engrave s p i X) (z.engrave s p i Y) X Y := by
  have bn := zero_le_one.trans (z.band_one s)
  refine ⟨by trop,bn,z.engrave_fits s i h.hp hx.fits,z.engrave_fits s i h.hp hy.fits,
    fun t u _ => ?_⟩
  rw [z.cut_engrave s i h.hp,z.cut_engrave s i h.hp]
  have l := h.room.leak_contract (hx.stable t) (hy.stable u)
  rw [← one_mul ((z.etch s p i (X.cut t)).leak _)] at l
  refine Spill.normalize _ _ _ _ zero_lt_one (by simpa using h.volume_large) ?_ l
  rw [one_mul, volume_X _ (by trop), mul_assoc]
  apply (AlmostLE.of_le (mul_le_mul_of_nonneg_left (z.band_both h.room.live).1
    h.fare_pos.le)).trans
  rw [mul_left_comm]
  exact h.volume.symm.le.mul_left_nonneg bn (by unfold band Scale.res'; rtrop only [h])

end OAI.NumberTheory.RankCircuits.Square.Station
