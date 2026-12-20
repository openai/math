module

public import OAI.NumberTheory.RankCircuits.Harp.Frame
public import OAI.NumberTheory.RankCircuits.NSA.Opack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open EC MatTrop

abbrev Vec := Col ⟶ᵢ ℝˢ
abbrev IntCol := Col ⟶ᵢ ℤˢ
abbrev Cols := Tile ⟶ᵢ IntCol

@[internal] def Stencil := Cols ×ᵢ fixed ℝ

namespace Stencil

@[internal] def vec (s : Stencil) : Cols := ifst s
@[internal] def size (s : Stencil) : ℝˢ := isnd s
@[internal] def mk (v : Cols) (d : ℝˢ) : Stencil := ipair v d

@[simp] theorem vec_mk (v d) : vec (mk v d) = v := by standardize; rfl
@[simp] theorem size_mk (v d) : size (mk v d) = d := by standardize; rfl

/-- Resolution weight **per degree**, at row `r` and clock `t`. -/
@[internal, trop_unfold] def rate (s : Stencil) (E : Env) (r : Row) (t : ℝˢ) :=
  rowPrice E r t * size s ^ 2

/-- Direction in unit resolution coordinates. -/
@[internal] def weight (s : Stencil) (b : Tile) : Vec :=
  opack fun i => (vec s b i : ℝˢ) / (size s * colScale i)

theorem weight_apply (s : Stencil) (b i) :
    weight s b i = (vec s b i : ℝˢ) / (size s * colScale i) := by standardize; rfl

@[internal] def axis (i : Col) : Stencil :=
  mk (opack fun _ => hsingle i 1) (colScale i)⁻¹

@[internal] def mesh (w : Tile ⟶ᵢ Vec) : Stencil :=
  mk (opack fun b => opack fun i => hfloor (w b i * (S * colScale i))) S

@[internal] def aim (x : Vec) (b : Tile) : Vec :=
  hmvec (htrans (hm (brace b))) x

@[internal] def physical (x : Vec) : Stencil := mesh (opack (aim x))

@[internal] def extra (i : Col) : Stencil := mesh (opack fun b => hcol (reserve b) i)

@[simp] theorem axis_size (i) : size (axis i) = (colScale i)⁻¹ :=
  size_mk ..

@[simp] theorem axis_vec (i b) : vec (axis i) b = hsingle i 1 := by standardize; rfl

@[simp] theorem axis_rate (i E r t) :
    rate (axis i) E r t = price E r t i := by rw [rate,axis_size,inv_pow,← div_eq_mul_inv]; rfl

@[simp] theorem mesh_size (w) : size (mesh w) = S := size_mk ..
@[simp] theorem physical_size (x) : size (physical x) = S := mesh_size ..
@[simp] theorem extra_size (i) : size (extra i) = S := mesh_size ..

theorem mesh_vec (w b i) :
    vec (mesh w) b i = hfloor (w b i * (S * colScale i)) := by standardize; rfl

@[simp] theorem axis_weight (i b) :
    weight (axis i) b = hsingle i 1 := by
  refine arr_ext fun k => ?_
  rw [weight_apply,axis_vec,axis_size]
  by_cases e : k = i
  · rw [e,inv_mul_cancel₀ (by trop),div_one]
    standardize; simp
  · standardize with e
    simp [e]

theorem mesh_close (w b) :
    gS.Tiny (hvnorm (weight (mesh w) b - w b)) := by
  have h (i : Col) : |(weight (mesh w) b - w b) i| ≤ S⁻¹ := by
    rw [Arr.sub_apply,weight_apply,mesh_vec,mesh_size]
    rw [div_sub' (show S * colScale i ≠ 0 by trop), abs_div]
    refine (div_le_div_of_nonneg_right ?_ (abs_nonneg _)).trans
      (show 1 / |S * colScale i| ≤ S⁻¹ by
        rw [one_div]
        exact inv_anti₀ (by trop) ((le_mul_of_one_le_right (by trop) (by trop)).trans (le_abs_self _)))
    rw [mul_comm (S * colScale _) (w b i), abs_sub_comm]
    standardize
    exact (abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))).trans_le (Int.fract_lt_one _).le
  trop [hvnorm_bound _ (by trop) h]

theorem physical_close (x b) :
    gS.Tiny (hvnorm (weight (physical x) b - aim x b)) := by
  rw [← show opack (aim x) b = aim x b by standardize; rfl]
  exact mesh_close _ b

theorem extra_close (i b) :
    gS.Tiny (hvnorm (weight (extra i) b - hcol (reserve b) i)) := by
  rw [← show (opack fun b => hcol (reserve b) i) b = hcol (reserve b) i by standardize; rfl]
  exact mesh_close _ b

@[internal, trop_unfold] def Sized (s : Stencil) := S⁻¹ ≤ size s ∧ size s ≤ S

theorem axis_sized (i) : Sized (axis i) := by rw [Sized, axis_size]; trop
theorem mesh_sized (w) : Sized (mesh w) := by rw [Sized, mesh_size]; trop
theorem physical_sized (x) : Sized (physical x) := mesh_sized _
theorem extra_sized (i) : Sized (extra i) := mesh_sized _

end Stencil

/-- Acyclic scale regime used by the rates and covariance laws. -/
@[trop_unfold] def Zone (G : Scale) := QS 1000 ≤ G ∧ G ≤ gS

theorem zone_gS : Zone gS := by trop

namespace Stencil

structure Sound (G : Scale) (s : Stencil) : Prop where
  sized : Sized s
  mod (b : Tile) : G.Mod (hvnorm (weight s b))

theorem axis_sound (G) (i) : Sound G (axis i) :=
  ⟨axis_sized i, fun b => by rw [axis_weight]; trop⟩

theorem physical_sound {G} (h : Zone G) {x} (hx : G.Mod (hvnorm x)) :
    Sound G (physical x) := by
  refine ⟨physical_sized x, fun b => ?_⟩
  rw [← sub_add_cancel (weight _ _) (aim x b)]
  have : G.Mod (hvnorm (aim x b)) := by unfold aim; trop [brace_size b]
  trop [physical_close x b]

theorem extra_sound {G} (h : Zone G) (i) : Sound G (extra i) := by
  refine ⟨extra_sized i, fun b => ?_⟩
  rw [← sub_add_cancel (weight _ _) (hcol (reserve b) i)]
  trop [extra_close i b,reserve_size b]

theorem rate_bounds {s} (hs : Sized s) (E) (r) {t} (ht : |t| ≤ clockCap) :
    (master E)⁻¹ ^ 2 ≤ rate s E r t ∧ rate s E r t ≺ₐ[S] 1 := by
  trop [clock_bound ht]

theorem Sound.vec_bound {G} {s} (hs : Sound G s) (h : Zone G) (b i) :
    ((vec s b i : ℤˢ) : ℝˢ) ≼ₐ[S] 1 := by
  have a := entry_le_hvnorm (weight s b) i
  rw [weight_apply] at a
  trop [hs.sized, hs.mod b]

end Stencil
end OAI.NumberTheory.RankCircuits.Harp
