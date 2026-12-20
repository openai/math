/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Fit
public import OAI.NumberTheory.RankCircuits.Square.STA.Straight
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)

theorem V_small (x : ℝˢ) : z.r.Mod (z.V x).dim := by
  change z.r.Mod (z.v x).obj.dim
  rw [Zone.dim_obj]
  have : z.r.Mod (z.B : z.G.R) := by unfold B; rtrop
  rtrop [z.dim_v_bound x,(z.v x).dim_nonneg]

theorem height_bot {A} : z.height (⊥ : z.C.Zone A) = 0 := z.Q.ht_bot

abbrev secBack (x : ℝˢ) : Back z (z.V x) (z.V₂ x) where
  wire := z.w
  cold := .ofProj (z.V x) (Hom.id _)
  hot p := .ofProj (z.V₂ x p) (Hom.id _)
  legal_out := by legal
  legal_hot' := by legal
  good := Stage.good_id (z.V x)
  good_hot := fun {p} _ => Stage.good_id (z.V₂ x p)
  size := z.V_small x
  cost := by
    rw [Stage.pull_id]
    change z.r.Mod (z.height (⊥ : z.C.Zone z.w))
    rw [height_bot]
    rtrop
  flat := by rw [Stage.pull_id]; exact z.ht_v _
  bot _ := by rw [Stage.pull_id,Stage.pull_id]; exact z.Q.red_bot _ (A := z.w)
  top _ := by rw [Stage.pull_id,Stage.pull_id]; rfl

@[legal] theorem legal_secBack : Legal z.secBack := by unfold secBack; legal

theorem slice_valid (x : ℝˢ) (p : HPrime) :
    (Portal.mount (z.slice x p)).Valid z.B := by
  apply Portal.valid_mount
  · exact (z.V₂ x p).rollIm_anti (by cash [z.B_pos])
  · exact z.slice_surj _ _
  · exact ((z.film x p).obj.rollIm z.B).proj_ker

abbrev secCover (x : ℝˢ) : Cover z.yard (z.V x) (z.Vy x) where
  hot := z.V₂ x
  root := (z.secBack x).label
  way p := .mount (z.slice x p)
  legal_out := by legal
  legal_way' := by legal
  valid := fun {p} _ => z.slice_valid x p

@[legal] theorem legal_secCover : Legal z.secCover := by unfold secCover; legal

/-- Section bundle. -/
def sec (x : ℝˢ) : z.curve.Bundle (z.V x) (z.Vy x) :=
  (z.secCover x).label

@[legal] theorem legal_sec : Legal z.sec := by unfold sec; legal

theorem sec_straight (x : ℝˢ) : (z.secCover x).Straight := by
  intro p _
  exact Portal.lattice_mount (z.slice x p)

theorem sec_pull (x : ℝˢ) (U : (z.V x).Sub) :
    (z.secCover x).base.cold.pull U = U.zone := Stage.pull_id U

theorem sec_vol (x : ℝˢ) (k : z.roof.Speed := z.roof.fast) : (z.sec x).vol k = 0 := by
  have h := z.sec_straight x
  have u := h.vol_le k
  rw [z.sec_pull] at u
  exact le_antisymm (u.trans_eq (z.height_bot (A := z.w))) (h.vol_nonneg k)

theorem sec_upper {x : ℝˢ} (U : (z.V x).Sub)
    (k : z.roof.Speed := z.roof.fast) : (z.sec x).d U k ≤ 0 := by
  rw [← z.sec_vol x k]
  exact (z.sec_straight x).le_vol U k

theorem sec_lower {x : ℝˢ} (U : (z.V x).Sub)
    (k : z.roof.Speed := z.roof.fast) :
    -(z.sec x).d U k ≤ z.height U.zone := by
  rw [← zero_sub,← z.sec_vol x k,← z.sec_pull]
  exact (z.sec_straight x).loss U k

theorem secBack_arrow {x y : ℝˢ} {A} (h : z.Pass x y A) :
    (z.secBack x).label.Arrow (z.secBack y).label
      (z.vx x y A) (fun p => z.vy₂ p x y A) := by
  refine ⟨z.track A, ?_, ?_⟩
  · exact z.maps_vx (f := z.vx x y A) (Hom.id _) (Hom.id _) h (by ext; simp)
  · intro p hp
    exact z.maps_vy (f := z.vy₂ p x y A) (Hom.id _) (Hom.id _) h hp (by ext; simp)

theorem sec_arrow {x y : ℝˢ} {A} (h : z.Pass x y A) :
    (z.sec x).Arrow (z.sec y) (z.vx x y A) (fun p => z.vy p x y A) :=
  ⟨fun p => z.vy₂ p x y A, z.secBack_arrow h, fun p hp =>
    Mounts.maps (f := z.vy₂ p x y A) (g := z.vy p x y A)
      (π := z.slice x p) (π' := z.slice y p) (z.slice_vy hp h)⟩

theorem sec_mark {x : ℝˢ} (U : (z.V x).Sub) :
    (z.sec x).mark U = -z.height U.zone := by
  rw [sec, (z.sec_straight x).mark,z.sec_pull,z.sec_pull]
  change z.height (⊥ : z.C.Zone z.w) - _ = _
  rw [height_bot,zero_sub]
  rfl

theorem secBack_red {x : ℝˢ} {p} (hp : z.Has p) (U : (z.V x).Sub) :
    ((z.secBack x).label.red p U).zone = z.red₂ p U.zone := by
  let D := (z.secBack x).label.red p U
  have e := (z.secBack x).pull_red hp U
  exact (Stage.pull_id D).symm.trans (e.trans (congrArg (z.red₂ p) (z.sec_pull x U)))

theorem sec_red {x : ℝˢ} (p : HPrime) (U : (z.V x).Sub) :
    (z.sec x).red p U =
      (z.slice x p).image ((z.film x p).inc.preimage ((z.secBack x).label.red p U)) :=
  rfl

end Station
end OAI.NumberTheory.RankCircuits.Square
