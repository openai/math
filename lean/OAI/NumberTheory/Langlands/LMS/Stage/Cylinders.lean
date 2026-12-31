module

public import OAI.NumberTheory.Langlands.LMSBlocks
public import OAI.NumberTheory.Langlands.LMS.AtlasAPI
public import OAI.NumberTheory.Langlands.LMS.Height.Rect
public import OAI.NumberTheory.Langlands.Arrows.Atlas.AtlasHom

/-!
# Stage cylinders as morphisms

Tensoring with the origin of an opposite row yields an exact functor,
tracking the cylinder on points. This is part of wave-gaussian G6, with a
version not requiring tensor additivity of degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.Stage

open Arrows Rows

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
variable [AtlasTheory] (U : Stage C n)

/-- Arithmetic atlas of a block. -/
abbrev table (g : Grade C) := U.atlas (blockView g)

/-- Bridge for a block. -/
abbrev link (g : Grade C) := U.atlasBridge (blockView g)

abbrev generic : U.G.Blocks :=
  ⟨fun g => (U.table g).gen, (U.link _).gen⟩

abbrev place (i) : (U.L i).Blocks :=
  ⟨fun g => (U.table g).loc i, (U.link _).loc i⟩

variable {g h : Grade C} {X : block g} {Y : block h}

/-- Atlas morphism for left cylinders. -/
@[instance_reducible]
def leftCyl (g) (Y : block h) :
    (U.table g).Hom (U.table (g * h)) ((blockTensor g h).right Y) (blockDim Y) :=
  ⟨U.generic.left g Y, fun i => (U.place i).left g Y⟩

/-- Atlas morphism for right cylinders. -/
@[instance_reducible]
def rightCyl (X : block g) (h) :
    (U.table h).Hom (U.table (g * h)) ((blockTensor g h).left X) (blockDim X) :=
  ⟨U.generic.right X h, fun i => (U.place i).right X h⟩

variable (p : (U.table g).gen.P X) (q : (U.table h).gen.P Y)

theorem sun_tensor (i : I) :
    (U.table (g * h)).sun i (U.generic.tensor p q) =
      (U.place i).tensor ((U.table g).sun i p) ((U.table h).sun i q) := by
  rcases zero_or_frames X Y with hz | ⟨A, B, ⟨j⟩, ⟨k⟩⟩
  · exact Scene.eq_of_isZero _ hz ..
  obtain ⟨x, rfl⟩ := ((U.link g).gen.pack j).surjective p
  obtain ⟨y, rfl⟩ := ((U.link h).gen.pack k).surjective q
  rw [U.generic.tensor_pack j k, ← (U.link _).pack_sun, ← (U.link g).pack_sun,
    ← (U.link h).pack_sun, (U.place i).tensor_pack j k, (U.R i).map_mul]

private theorem d_of_zero (hx : IsZeroA X) : (U.table g).d X p = 0 := by
  rw [Scene.eq_of_isZero _ hx p 0, Atlas.d_zero]

omit [AtlasTheory] in
private theorem rescale_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y z : EReal}
    (h : x + y ≤ z) :
    b * (a * x) + a * (b * y) ≤ ↑(a * b : ℝ) * z := by
  have hn : (0 : EReal) ≤ ↑(a * b : ℝ) := by exact_mod_cast mul_nonneg ha hb
  rw [mul_left_comm (b : EReal), ← mul_assoc, ← mul_assoc, ← EReal.coe_mul,
    ← EReal.left_distrib_of_nonneg_of_ne_top hn (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left h hn

theorem d_tensor :
    blockDim Y * (U.table g).d X p + blockDim X * (U.table h).d Y q ≤
      (U.table (g * h)).d _ (U.generic.tensor p q) := by
  by_cases hx : IsZeroA X
  · rw [d_of_zero _ _ hx, blockDim_zero hx, d_of_zero _ _ (isZero_tensor_left hx)]
    simp
  by_cases hy : IsZeroA Y
  · rw [d_of_zero _ _ hy, blockDim_zero hy, d_of_zero _ _ (isZero_tensor_right hy)]
    simp
  obtain ⟨A, ⟨j⟩⟩ := frame hx
  obtain ⟨B, ⟨k⟩⟩ := frame hy
  obtain ⟨x, rfl⟩ := ((U.link g).gen.pack j).surjective p
  obtain ⟨y, rfl⟩ := ((U.link h).gen.pack k).surjective q
  rw [U.generic.tensor_pack j k, (U.link g).d_pack, (U.link h).d_pack,
    (U.link (g * h)).d_pack, Row.dim_mul, blockDim_frame j, blockDim_frame k]
  apply rescale_add A.dim_pos.le B.dim_pos.le
  simpa [U.neutral.top_zero] using U.ht.le_d_mul x y

private theorem sun_zero (i) (X : block g) :
    (U.table g).sun i (X := X) 0 = 0 :=
  dist_eq_zero.mp (((U.table g).sun i).norm 0 |>.trans (dist_self _))

theorem leftCyl_valid (g) (Y : block h) : (U.leftCyl g Y).Valid where
  sun i {_} p := ((U.sun_tensor (Y := Y) p 0 i).trans (by rw [sun_zero]; rfl)).symm
  mul_d_le {_ p} _ := by simpa [Atlas.d_zero] using! U.d_tensor (Y := Y) p 0

theorem rightCyl_valid (X : block g) (h) : (U.rightCyl X h).Valid where
  sun i {_} p := ((U.sun_tensor (X := X) 0 p i).trans (by rw [sun_zero]; rfl)).symm
  mul_d_le {_ p} _ := by simpa [Atlas.d_zero] using! U.d_tensor (X := X) 0 p

theorem d_rect (hr : U.ht.Rect) (hp : IsLamp p) (hq : IsLamp q) :
    rk q * (U.table g).d X p + rk p * (U.table h).d Y q ≤
      (U.table (g * h)).d _ (U.generic.tensor p (Y := Y) 0 ⊓ U.generic.tensor 0 q) := by
  by_cases hx : IsZeroA X
  · rw [d_of_zero _ _ hx, Scene.rk_of_isZero _ hx, d_of_zero _ _ (isZero_tensor_left hx)]
    simp
  by_cases hy : IsZeroA Y
  · rw [d_of_zero _ _ hy, Scene.rk_of_isZero _ hy, d_of_zero _ _ (isZero_tensor_right hy)]
    simp
  obtain ⟨A, ⟨j⟩⟩ := frame hx
  obtain ⟨B, ⟨k⟩⟩ := frame hy
  obtain ⟨x, rfl⟩ := ((U.link g).gen.pack j).surjective p
  obtain ⟨y, rfl⟩ := ((U.link h).gen.pack k).surjective q
  rw [SceneBridge.isLamp_pack_iff] at hp hq
  rw [← (U.link h).gen.pack_zero k, ← (U.link g).gen.pack_zero j,
    U.generic.tensor_pack j k, U.generic.tensor_pack j k, ← SceneBridge.pack_inf,
    (U.link g).d_pack, (U.link h).d_pack, (U.link (g * h)).d_pack, Row.dim_mul,
    SceneBridge.rk_pack, SceneBridge.rk_pack, EReal.coe_mul, EReal.coe_mul]
  refine le_trans (le_of_eq ?_) (rescale_add A.dim_pos.le B.dim_pos.le (hr hp hq))
  ac_rfl

/-! ### Reading the morphisms -/

/-- Left (generic) cylinder on packed points. -/
theorem leftCyl_pack_gen {A B} (j : Frame X A) (k : Frame Y B) (x : U.G A) :
    (U.leftCyl g Y).gen ((U.link g).gen.pack j x) =
      (U.link (g * h)).gen.pack (j.tensor k) (U.G.mul x 0) := by
  simpa only [SceneBridge.pack_zero] using! U.generic.tensor_pack j k x 0

theorem leftCyl_pack_loc (i) {A B} (j : Frame X A) (k : Frame Y B) (x : U.L i A) :
    (U.leftCyl g Y).loc i (((U.link g).loc i).pack j x) =
      ((U.link (g * h)).loc i).pack (j.tensor k) ((U.L i).mul x 0) := by
  simpa only [SceneBridge.pack_zero] using! (U.place i).tensor_pack j k x 0

theorem rightCyl_pack_gen {A B} (j : Frame X A) (k : Frame Y B) (y : U.G B) :
    (U.rightCyl X h).gen ((U.link h).gen.pack k y) =
      (U.link (g * h)).gen.pack (j.tensor k) (U.G.mul 0 y) := by
  simpa only [SceneBridge.pack_zero] using! U.generic.tensor_pack j k 0 y

theorem rightCyl_pack_loc (i) {A B} (j : Frame X A) (k : Frame Y B) (y : U.L i B) :
    (U.rightCyl X h).loc i (((U.link h).loc i).pack k y) =
      ((U.link (g * h)).loc i).pack (j.tensor k) ((U.L i).mul 0 y) := by
  simpa only [SceneBridge.pack_zero] using! (U.place i).tensor_pack j k 0 y

theorem leftCyl_sends (g) {Y Y' : block h} (f : Mor Y Y') :
    (U.leftCyl g Y).Sends (U.leftCyl g Y') ((blockTensor g h).rightAT f) where
  gen x := U.generic.arr_tensor (ArrowSys.refl _ x) (Scene.origin _ f)
  loc i _ x := (U.place i).arr_tensor (ArrowSys.refl _ x) (Scene.origin _ f)

theorem rightCyl_sends {X X' : block g} (f : Mor X X') (h) :
    (U.rightCyl X h).Sends (U.rightCyl X' h) ((blockTensor g h).leftAT f) where
  gen x := U.generic.arr_tensor (Scene.origin _ f) (ArrowSys.refl _ x)
  loc i _ x := (U.place i).arr_tensor (Scene.origin _ f) (ArrowSys.refl _ x)

end OAI.NumberTheory.Langlands.LMS.Stage
