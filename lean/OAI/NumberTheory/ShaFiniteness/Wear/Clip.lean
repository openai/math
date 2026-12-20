module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.RankCircuits.Rectangle.Notch
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval

/-!
# Notched suffix
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Stamp)

def clip (a : ℕˢ) : (u.z.X (lip s)).Sub :=
  (u.z.res (lip s) (u.z.notch (lip s) a)).ker

theorem ker_le {v w : Slot} (hw : w ≤ lip s) (h : v ≤ w) :
    (u.z.res (lip s) w).ker ≤ (u.z.res (lip s) v).ker := by
  rw [←u.z.res_comp (u.lip_live _) hw h]
  intro _ x hx
  simp [Hom.mem_ker, Hom.mem_ker.mp hx]

theorem clip_anti : Antitone (u.clip s) :=
  fun _ _ h => u.ker_le s (u.z.notch_le ..) (u.z.notch_mono _ h)

theorem ker_width {v : Slot} (h : v ≤ lip s) :
    (u.z.res (lip s) v).ker.dim = u.z.G.res (lip s).mu - u.z.G.res v.mu := by
  rw [eq_sub_iff_add_eq, ← u.z.dim_X (u.lip_live _), ← u.z.dim_X ((u.lip_live _).mono h)]
  simpa [Hom.range_eq_top_iff.mpr (u.z.res_surj (u.lip_live _) h)]
    using (u.z.res (lip s) v).dim_ker_add_range

theorem clip_width (a) :
    (u.clip s a).dim = u.z.G.res (lip s).mu - u.z.G.res (u.z.notch (lip s) a).mu :=
  u.ker_width s (u.z.notch_le ..)

theorem clip_zero : u.clip s 0 = ⊤ := by
  apply HX.Obj.Sub.eq_of_le_of_dim_ge le_top
  rw [u.clip_width, u.z.notch_zero_mu, sub_zero, ←u.z.dim_X (u.lip_live _)]
  exact le_rfl

variable {s} {t : Stamp}

private theorem clip_data (h : t.Thin s) :
    let v := u.z.notch (lip s) ((lip t).m u.z.n)
    lip t ≤ v ∧ u.z.G.res v.mu = u.z.G.res (lip t).mu := by
  have e : (lip t).I = (lip s).I := by standardize; exact h.1
  have c : 0 ≤ (u.z.notch (lip s) ((lip t).m u.z.n)).t - (lip t).t ∧
      (u.z.notch (lip s) ((lip t).m u.z.n)).t - (lip t).t ≤ 1 / u.z.n := by
    rw [u.z.notch_t]
    have p := u.z.n_pos
    standardize with p
    have hp := Nat.cast_pos (α:=ℝ) |>.mpr p
    rw [Stamp.m]
    constructor
    · rw [sub_nonneg, le_min_iff, le_div_iff₀ hp, mul_comm t.t]
      exact ⟨h.2, le_max_of_le_left (Nat.le_ceil _)⟩
    · rw [sub_le_iff_le_add]
      apply min_le_of_right_le
      rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', mul_comm t.t, add_comm]
      exact max_le (Nat.ceil_lt_add_one (mul_nonneg hp.le t.t_pos.le)).le
        (le_add_of_nonneg_left (mul_nonneg hp.le t.t_pos.le))
  constructor
  · rw [Slot.le_def, u.z.notch_I,e,HB.subset]
    exact ⟨⟨le_rfl,le_rfl⟩,sub_nonneg.mp c.1⟩
  unfold Slot.mu Slot.ell
  rw [u.z.notch_I, ←e]
  have mod₀ : u.z.G.Mod (lip t).t := by rw [lip_t]; trop
  have mod₁ : u.z.G.Mod (u.z.notch (lip s) ((lip t).m u.z.n)).t := by trop
  apply (Scale.res_eq_iff (by trop) (by trop)).mpr
  rw [AlmostEq, ←sub_mul]
  trop

theorem clip_thin (h : t.Thin s) :
    u.clip s ((lip t).m u.z.n) = (u.z.res (lip s) (lip t)).ker := by
  obtain ⟨j,e⟩ := u.clip_data h
  apply HX.Obj.Sub.eq_of_le_of_dim_ge (u.ker_le s (u.z.notch_le ..) j)
  rw [u.ker_width s (j.trans (u.z.notch_le ..)), u.ker_width s (u.z.notch_le ..), e]

theorem clip_maps (a : ℕˢ) {T : u.d.Bop} (h : T.Rat) :
    (u.playX (lip s) T).image (u.clip s a) ≤ u.clip s a := by
  refine Hom.image_le.mpr (fun _ x hx => Hom.mem_preimage.mpr ?_)
  rw [clip,Hom.mem_ker,←Hom.comp_apply,u.playX_res (u.lip_live _) (u.z.notch_le ..) h,
    Hom.comp_apply, Hom.mem_ker.mp hx]
  simp

end OAI.NumberTheory.ShaFiniteness.Init.Play
