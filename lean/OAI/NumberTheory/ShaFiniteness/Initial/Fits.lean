module
public import OAI.NumberTheory.ShaFiniteness.Initial.World
public import OAI.NumberTheory.RankCircuits.Square.STA.Width

/-!
# Bounds passing slot labels at canonical mode
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

open scoped CastFees

def factor (κ : ℝ) : ℝ := 2*(κ + 2)
def ceiling (κ : ℝ) (s : Stamp) : ℝ := factor κ * s.t^2 / s.a

namespace Play
variable (u : Play) (s : Stamp)

theorem factor_pos : 0 < factor u.κ := by
  unfold factor; linarith [u.big]

@[simp] theorem lip_mu : (lip s).mu = std s.width := by standardize; rfl
@[simp] theorem lip_nu : (lip s).nu = std s.nu := by standardize; rfl

theorem dim_X : (u.z.X (lip s)).dim = u.z.G.ofReal s.width := by
  rw [u.z.dim_X (u.lip_live s),lip_mu,Scale.res_std]

theorem tax_le :
    u.z.tax (lip s) ≤ std (ceiling u.κ s) := by
  have h := mul_le_mul_of_nonneg_left (lip s).self_bounds.2
    (show 0 ≤ u.z.K0 + 2 by trop)
  refine h.trans (le_of_eq ?_)
  rw [lip_a,lip_t]
  change (std u.κ + (2 : ℝˢ)) * _ = _
  standardize; unfold ceiling factor; ring

theorem can_upper (w : ℝ) (X) :
    (u.z.slot (lip s) (std w) .canon).d X ≤ₐ[2]
      u.z.G.ofReal (ceiling u.κ s + max w 0 * s.nu) := by
  have h := u.z.slot_upper_canon (u.lip_mod s) (x := std w) (by trop) X
  rw [lip_nu] at h
  have e : std (ceiling u.κ s + max w 0 * s.nu) =
      std (ceiling u.κ s) + max (std w) 0 * (std s.nu : ℝˢ) := by standardize; rfl
  have b := add_le_add_left (u.tax_le s) (max (std w) 0 * (std s.nu : ℝˢ))
  rtrop

theorem fits_can (w : ℝ) : RC.Fits (u.z.slot (lip s) (std w) .canon) := by
  have hs := u.lip_live s
  have b : (u.z.slot (lip s) (std w) .canon).vol ≤ₐ[2] _ :=
    u.can_upper s w ⊤
  refine ⟨by rw [u.dim_X]; exact (HasSt.ofReal _ _).bdd, ?_,
    ⟨_, (HasSt.ofReal _ _).bdd, u.can_upper s w⟩⟩
  have hv := u.z.slot_vol_canon hs (x := std w) (by trop)
  have hl := u.z.intercept_lower hs
  rw [lip_mu,lip_nu] at hl
  rw [lip_nu] at hv
  rtrop [u.z.gaps]

theorem width {w : ℝ} (hw : 0 ≤ w) : u.z.Width (std w) :=
  ⟨by standardize; exact hw, by trop⟩

theorem dim_V {w : ℝ} (hw : 0 ≤ w) : (u.z.V (std w)).dim = u.z.G.ofReal w := by
  rw [u.z.dim_V (u.width hw), Scale.res_std]

theorem fits_sec {w : ℝ} (hw : 0 ≤ w) : RC.Fits (u.z.sec (std w)) := by
  refine ⟨by rw [u.dim_V hw]; exact (HasSt.ofReal _ _).bdd,
    by rw [u.z.sec_vol]; trop,
    ⟨0, by trop, fun X => .of_le (u.z.sec_upper X)⟩⟩


theorem port [RCPortalTheory] : ∃ v : Port, v.toPlay = u := by
  obtain ⟨W,i,⟨P⟩⟩ := RCPortalTheory.create u.venue u.d.wt (fun _ => rfl)
    (by change 1 ≺ u.z.bar; trop) u.has ⟨_,_,_,u.fits_sec (w := 0) le_rfl⟩
  exact ⟨@Port.mk u W i P, rfl⟩

end Play

namespace Tile
variable {u : Port} {s : Stamp} (t : Tile u s)

theorem volume : t.obj.vol = s.width := by
  have h := t.cold.st_vol
  rw [u.dim_X] at h
  exact h.unique (HasSt.ofReal _ _)

theorem upper_zero : (t.can 0).mass ≤ ceiling u.κ s := by
  obtain ⟨U, -, e⟩ := (t.link 0).attain (t.can 0).deg_top
  have h := u.can_upper s 0 U
  rw [max_self, zero_mul, add_zero] at h
  exact le_trans (le_add_of_nonneg_right (t.link 0).bias_nonneg)
    ((e.le (HasSt.ofReal _ _)).mpr h)

end Tile
end OAI.NumberTheory.ShaFiniteness.Init
