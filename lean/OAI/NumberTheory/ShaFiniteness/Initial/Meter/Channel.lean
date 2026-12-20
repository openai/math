module
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Panes
public import OAI.NumberTheory.EllipticRank.Rebase.Bind
public import OAI.NumberTheory.EllipticRank.Rebase.Result
public import OAI.NumberTheory.EllipticRank.QBar.Flat

/-!
# Multiplexed station cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Play

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

/-- A lane family of full-tape good cuts. -/
structure Channel (u : Play) where
  band : u.h.I → u.z.C.Zone u.z.w
  legal_band : Legal band
  good (i) : GoodCut u.z.toPlates u.z.grid (band i)

attribute [legal] Channel.legal_band

local instance (u : Setup) : OAI.NumberTheory.EllipticRank.Casting.StageSize.floorG.Light u.primes := u.stage.light_finish

namespace Channel

variable {u : Play} (C D : u.Channel) {x y : ℝˢ}

def crop (x) (i) := u.z.restrict (C.band i) x

@[legal] theorem legal_crop (x) : Legal (C.crop x) := by unfold crop; legal

def mix (x) := mux (u.lane x) (C.crop x)

def level : u.z.G.R := ravg fun i => u.z.mass (C.band i)

theorem vx_crop {A} (h : u.z.Pass x y A) (i) :
    (u.z.vx x y A).image (C.crop x i) ≤ C.crop y i := by
  -- GoodCut variant of Sync.vx from OAI/NumberTheory/EllipticRank/Rebase/Bind.lean, which gives credits.
  rw [Hom.image_le]
  intro _ a ha
  obtain ⟨b,hb,_,rfl⟩ := Obj.mem_hull.mp ha
  rw [Hom.mem_preimage,u.z.vx_view h]
  exact Obj.mem_hull.mpr ⟨_,(C.good i).track A (Zone.act_mem_image _ hb),_,rfl⟩

theorem mono_crop (hx : u.z.Width x) (i) : MonoTrack (u.lane x) (u.flip x) (C.crop x i) where
  lane j := C.vx_crop (u.pane_pass hx j) i
  stable a b := C.vx_crop (u.swapMat_pass hx a b) i

theorem dim_mix_inf (hx : u.z.Width x) :
    (C.mix x ⊓ D.mix x).dim = ravg fun i => (C.crop x i ⊓ D.crop x i).dim :=
  (u.stereo hx).dim_inf (C.mono_crop hx) (D.mono_crop hx)

theorem dim_mix (hx : u.z.Width x) :
    (C.mix x).dim = u.z.G.res x * C.level := by
  rw [mix, (u.stereo hx).dim_avg (C.mono_crop hx), level, ← ravg_mul _ (by legal)]
  apply congrArg ravg
  exact funext fun i => ((C.good i).dim_restrict hx).trans (mul_comm ..)

theorem level_dim : C.level = (C.mix 1).dim := by
  rw [C.dim_mix (by trop), Scale.res_one, one_mul]

theorem unit_dim (u : Play) : (u.z.V 1).dim = 1 := by
  rw [u.z.dim_V_mass (by trop), u.z.unit_eq, Scale.res_one, one_mul]

theorem level_nonneg : 0 ≤ C.level := C.level_dim.symm ▸ Sub.dim_nonneg _

theorem level_le : C.level ≤ 1 := C.level_dim ▸ ((C.mix 1).dim_le.trans_eq (unit_dim u))

theorem ht_crop (x i) : u.z.height (C.crop x i).zone = 0 := by
  rw [crop, u.z.zone_restrict]
  exact u.z.Q.ht_zero_inf (C.good i).ht (u.z.ht_v _)

theorem ht_lane (hx : u.z.Width x) (i) :
    u.z.height ((u.lane x i).image (C.crop x i)).zone = 0 := by
  obtain ⟨_,e⟩ := u.z.vx_desc (u.pane_pass hx i)
  rw [lane,e,Descends.zone_image]
  exact u.z.Q.ht_zero_image_sup (C.ht_crop ..) u.z.ht_den _

theorem ht_mix (hx : u.z.Width x) : u.z.height (C.mix x).zone = 0 := by
  rw [mix,mux,Sub.join_eq,Hom.codiag,Descends.zone_image,Sub.zone_pi]
  refine u.z.Q.ht_zero_image_sup ?_ u.z.ht_den _
  rw [u.z.Q.ht_pi (fun i => ((u.lane x i).image (C.crop x i)).zone)]
  calc
    _ = Scale.sum (fun _ : u.h.I => (0 : u.z.G.R)) := by
      apply congrArg Scale.sum; exact funext (C.ht_lane hx)
    _ = 0 := by simp

end Channel
end OAI.NumberTheory.ShaFiniteness.Init.Play
