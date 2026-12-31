module

public import OAI.NumberTheory.Langlands.LMS.AtlasAPI
import OAI.NumberTheory.Langlands.LMS.SceneClosure
import OAI.NumberTheory.Langlands.LMS.SceneBridge.ScenePack
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic

/-!
# Atlas of a stage
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LMS
namespace AtlasConstruction

open Arrows
variable {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}
  {v : Rows.View C D} {X Y : D} {A B : Row C}
  {G L : LMS C} {T W : Scene D}

theorem descend (b : SceneBridge G v T) {Q : Type} (o : Q)
    (g : ∀ {A}, v.Frame X A → G A → Q)
    (hg : ∀ {A B} (i : v.Frame X A) (j : v.Frame X B) x,
      g j (G.act (i.mapIso j (.refl X)) x) = g i x) :
    ∃ f : T.P X → Q, (IsZeroA X → ∀ x, f x = o) ∧
      ∀ {A} (i : v.Frame X A) x, f (b.pack i x) = g i x := by
  by_cases hx : IsZeroA X
  · exact ⟨fun _ => o, fun _ _ => rfl, fun i => (i.not_isZero hx).elim⟩
  obtain ⟨A, ⟨j⟩⟩ := v.exists_frame hx
  refine ⟨fun x => g j ((b.pack j).symm x), fun h => (hx h).elim, fun i x => ?_⟩
  have h := b.pack_act i j (.refl X) x
  rw [ArrowSys.tr_refl] at h
  beta_reduce
  rw [← h, OrderIso.symm_apply_apply, hg]

theorem solar (b : SceneBridge G v T) (c : SceneBridge L v W) (R : G.Solar L) :
    ∃ S : T.Solar W, ∀ {X A} (i : v.Frame X A) x, S (b.pack i x) = c.pack i (R x) := by
  choose f _ hf using fun X => descend b (X := X) 0 (fun i x => c.pack i (R x))
    (by intros; rw [R.map_act, c.pack_act, ArrowSys.tr_refl])
  refine ⟨{
    app := f _
    map_arr := ?_
    map_shift := ?_
    norm := ?_
  }, fun i x => hf _ i x⟩
  · intro X Y x y g h
    by_cases hx : IsZeroA X
    · rw [hx.eq_from g]; exact W.arrow.arr_zero ..
    by_cases hy : IsZeroA Y
    · rw [hy.eq_to g]; exact W.arrow.arr_zero ..
    obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
    obtain ⟨_, ⟨j⟩⟩ := v.exists_frame hy
    obtain ⟨_, rfl⟩ := (b.pack i).surjective x
    obtain ⟨_, rfl⟩ := (b.pack j).surjective y
    rw [b.arr_iff, Stable] at h
    rw [hf, hf, c.arr_iff, Stable, ← R.map_sum, ← R.map_act, h]
  · intro X x r
    by_cases hx : IsZeroA X
    · exact (W.arrow.subsingleton_of_isZero hx).elim ..
    obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
    obtain ⟨_, rfl⟩ := (b.pack i).surjective x
    rw [← b.pack_shift, hf, hf, R.map_shift, c.pack_shift]
  · intro X x
    by_cases hx : IsZeroA X
    · rw [(W.arrow.subsingleton_of_isZero hx).elim (f X x) 0,
        (T.arrow.subsingleton_of_isZero hx).elim x 0, dist_self, dist_self]
    obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
    obtain ⟨_, rfl⟩ := (b.pack i).surjective x
    rw [hf, ← b.pack_zero i, ← c.pack_zero i, b.dist_pack, c.dist_pack, R.dist_zero]

variable {I : Type} {n : I → ℝ}

structure Prelude (U : Stage C n) (v : Rows.View C D) where
  T : Scene D
  b : SceneBridge U.G v T
  W : I → Scene D
  c (l) : SceneBridge (U.L l) v (W l)
  S (l) : T.Solar (W l)
  S_pack (l) {X : D} {A : Row C} (i : v.Frame X A) (x) :
    S l (b.pack i x) = (c l).pack i (U.R l x)
  d (X : D) : T.P X → EReal
  d_null {X : D} (hx : IsZeroA X) (x) : d X x = 0
  d_pack {X : D} {A : Row C} (i : v.Frame X A) (x) :
    d X (b.pack i x) = ↑A.dim * U.ht.d x

namespace Prelude

theorem nonempty (U : Stage C n) (v : Rows.View C D) : Nonempty (Prelude U v) := by
  obtain ⟨T, ⟨b⟩⟩ := sceneTheory.exists_bridge U.G v
  choose W c' using fun l => sceneTheory.exists_bridge (U.L l) v
  let c := fun l => (c' l).some
  choose S hS using fun l => solar b (c l) (U.R l)
  choose d h0 hd using fun X => descend b (X := X) (0 : EReal)
    (fun {A} _ x => ↑A.dim * U.ht.d x)
    (fun i j x => by rw [U.ht.d_act, i.dim_eq j])
  exact ⟨⟨T, b, W, c, S, hS, d, h0 _, hd _⟩⟩

variable {U : Stage C n} (a : Prelude U v)

theorem J_pack (l) (i : v.Frame X A) (x z) :
    (a.S l).J (a.b.pack i x) ((a.c l).pack i z) = A.dim * (U.R l).J x z := by
  apply Filter.Tendsto.limUnder_eq
  refine (((jTheory.laws (U.R l)).J_seq x z).const_mul A.dim).congr' (.of_forall fun t => ?_)
  beta_reduce
  rw [← a.b.pack_dilate, a.S_pack, ← a.b.pack_zero i, SceneBridge.dist_pack_sq,
    SceneBridge.dist_pack_sq]
  ring

theorem d_anchor (X : D) (r) : a.d X (a.T.anchor X r) = 0 := by
  by_cases hx : IsZeroA X
  · exact a.d_null hx _
  obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
  rw [← a.b.pack_anchor i, a.d_pack, U.ht.d_shift, U.ht.d_zero, U.neutral.top_zero]
  simp

theorem nonpos (x : a.T.P X) : a.d X x ≤ 0 := by
  by_cases hx : IsZeroA X
  · exact (a.d_null hx x).le
  obtain ⟨A, ⟨i⟩⟩ := v.exists_frame hx
  obtain ⟨_, rfl⟩ := (a.b.pack i).surjective x
  rw [a.d_pack]
  exact (mul_le_mul_of_nonneg_left (U.neutral.nonpos _) (EReal.coe_nonneg.mpr A.dim_pos.le)).trans
    (mul_zero _).le

private theorem to_div {c : ℝ} (hc : 0 < c) (x y : EReal) :
    ↑c * x < y ↔ x < ↑c⁻¹ * y := by
  contrapose!
  constructor
  · intro h
    simpa [← mul_assoc, ← EReal.coe_mul, hc.ne'] using
      mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
  · intro h
    simpa [← mul_assoc, ← EReal.coe_mul, hc.ne'] using
      mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)

theorem usc (X : D) : UpperSemicontinuous (a.d X) := by
  intro x r h
  by_cases hx : IsZeroA X
  · rw [a.d_null hx] at h
    exact .of_forall fun y => (a.d_null hx y).trans_lt h
  obtain ⟨A, ⟨i⟩⟩ := v.exists_frame hx
  have test (y) : a.d X y < r ↔ U.ht.d ((a.b.pack i).symm y) < ↑A.dim⁻¹ * r := by
    rw [← to_div A.dim_pos, ← a.d_pack i, OrderIso.apply_symm_apply]
  exact (((U.ht.usc A).comp (a.b.continuous_symm i)) x _ ((test x).mp h)).mono fun y => (test y).mpr

theorem tr (e : IsoA X Y) (x) : a.d Y (a.T.arrow.tr e x) = a.d X x := by
  by_cases hx : IsZeroA X
  · rw [a.d_null hx, a.d_null (hx.of_iso e.symm)]
  obtain ⟨A, ⟨i⟩⟩ := v.exists_frame hx
  obtain ⟨_, rfl⟩ := (a.b.pack i).surjective x
  rw [← a.b.pack_act i (i.transport e), a.d_pack, a.d_pack, U.ht.d_act]

open SceneConstruction

theorem pair (x : a.T.P X) (y : a.T.P Y) :
    a.d _ (a.T.arrow.pair x y) = a.d X x + a.d Y y := by
  by_cases hx : IsZeroA X
  · have h : a.T.arrow.tr (dropLeft hx Y) (a.T.arrow.pair x y) = y :=
      (a.T.arrow.tr_eq ..).mpr ⟨a.T.arrow.pair_snd .., a.T.arrow.pair_inr ..⟩
    rw [← a.tr (dropLeft hx Y), h, a.d_null hx, zero_add]
  by_cases hy : IsZeroA Y
  · have h : a.T.arrow.tr (dropRight X hy) (a.T.arrow.pair x y) = x :=
      (a.T.arrow.tr_eq ..).mpr ⟨a.T.arrow.pair_fst .., a.T.arrow.pair_inl ..⟩
    rw [← a.tr (dropRight X hy), h, a.d_null hy, add_zero]
  obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
  obtain ⟨_, ⟨j⟩⟩ := v.exists_frame hy
  obtain ⟨_, rfl⟩ := (a.b.pack i).surjective x
  obtain ⟨_, rfl⟩ := (a.b.pack j).surjective y
  rw [← a.b.pack_sum, a.d_pack, a.d_pack, a.d_pack, U.ht.d_sum]

theorem augmented (s : Finset I) (z : ∀ l, (a.W l).P X) :
    Supermodular (fun x => a.d X x + ↑(∑ l ∈ s, n l * (a.S l).J x (z l))) := by
  intro x y
  by_cases hx : IsZeroA X
  · rw [(a.T.arrow.subsingleton_of_isZero hx).elim y x, sup_idem, inf_idem]
  obtain ⟨A, ⟨i⟩⟩ := v.exists_frame hx
  let z' : ∀ l, U.L l A := fun l => ((a.c l).pack i).symm (z l)
  have hn := EReal.coe_nonneg.mpr A.dim_pos.le
  have d := EReal.left_distrib_of_nonneg_of_ne_top hn (EReal.coe_ne_top _)
  have e (x : U.G A) : a.d X (a.b.pack i x) +
      ↑(∑ l ∈ s, n l * (a.S l).J (a.b.pack i x) (z l)) = ↑A.dim * U.ht.adj s z' x := by
    rw [a.d_pack, Height.adj, d, ← EReal.coe_mul, Finset.mul_sum]
    refine congrArg (fun t : ℝ => _ + (t : EReal)) (Finset.sum_congr rfl fun l _ => ?_)
    have h := a.J_pack l i x (z' l)
    rw [show (a.c l).pack i (z' l) = z l from OrderIso.apply_symm_apply ..] at h
    rw [h, mul_left_comm]
  obtain ⟨_, rfl⟩ := (a.b.pack i).surjective x
  obtain ⟨_, rfl⟩ := (a.b.pack i).surjective y
  beta_reduce
  rw [← a.b.pack_sup, ← a.b.pack_inf, e, e, e, e, ← d, ← d]
  exact mul_le_mul_of_nonneg_left (U.ht.ref_supermod ..) hn

@[instance_reducible]
def atlas : Atlas n D where
  n_pos := U.pos
  gen := a.T
  genCone := a.b.cone U.cone
  loc := a.W
  sun := a.S
  d := a.d
  d_bdd _ := ⟨0, fun _ _ => (a.nonpos _).trans (by simp)⟩
  d_usc X x _ _ h := by
    obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.mp (a.usc X x _ h)
    exact ⟨ε, hε, fun _ _ h => h' (by rwa [dist_comm])⟩
  d_zero X := by simpa using a.d_anchor X 0
  d_one_ne_bot _ := by rw [a.d_anchor]; simp
  d_pair _ _ := a.pair ..
  d_tr e _ _ := a.tr e _
  augmented _ _ s z _ := a.augmented s z _ _

def bridge : U.AtlasBridge v a.atlas where
  gen := a.b
  loc := a.c
  pack_sun _ _ _ _ _ := (a.S_pack ..).symm
  j_pack _ _ _ _ _ _ := a.J_pack ..
  d_pack := a.d_pack
  flat := {
    d_nonpos _ _ _ := a.nonpos _
    d_one _ := a.d_anchor ..
  }

end Prelude
end AtlasConstruction

public theorem atlasTheory : AtlasTheory where
  exists_bridge U v := by
    obtain ⟨a⟩ := AtlasConstruction.Prelude.nonempty U v
    exact ⟨_, ⟨a.bridge⟩⟩

end OAI.NumberTheory.Langlands.LMS
