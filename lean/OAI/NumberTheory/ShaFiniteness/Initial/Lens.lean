module
public import OAI.NumberTheory.ShaFiniteness.Initial.Arc

/-!
# Vanishing-depth implication
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


private theorem transfer (z : Station) {s t r p k x} (h : z.Pairing t r p k)
    (hs : z.Live s) (hrs : r ≤ s)
    (hx : z.Width x) (q) (hq : z.G.res ((r.t - t.t) * p.log / r.b) = q) :
    (z.ey s p x).preimage ((z.Y s p .canon).rollIm q) ≤
    (z.ey t p x).preimage ((z.Y t p .canon).rollIm q) := by
  have b := z.lo_ker_le h; rw [hq] at b
  have lift : (z.lo t r p).preimage ((z.Lens t r p).rollIm q) ≤ (z.Y t p .canon).rollIm q := by
    rw [← show (z.lo t r p).image ((z.Y t p .canon).rollIm q) = (z.Lens t r p).rollIm q by
      rw [Hom.image_rollIm,(z.lo_surj h).range]; rfl, Hom.preimage_image]
    exact sup_le b le_rfl
  intro _ a ha
  rw [Hom.mem_preimage] at ha ⊢
  apply lift
  rw [Hom.mem_preimage, ← Hom.comp_apply, z.lo_ey h hx, Hom.comp_apply,
    ← z.resY_ey hs hrs h.has hx, Hom.comp_apply]
  exact Hom.apply_mem_rollIm _ (Hom.apply_mem_rollIm _ ha)

namespace Strip
variable {u : Cutting} {x} (X : Strip u x) (v : FinPlace u.d.K) (s t : Stamp)

theorem lens
    (ha : s.a ≤ v.1.val * t.a)
    (hb : v.1.val * t.b ≤ s.b)
    (ht : t.t ≤ s.t) {a} (h : a ∈ X.B.base v) (k : X.ey s v a = 0) :
    X.ey t v a ∈ ((u.plate t).base v).down
        ((s.t - t.t) * Real.log v.1.val / (v.1.val * t.b)) := by
  have p1 : (1 : ℝ) < v.1.val := by exact_mod_cast v.1.prop.one_lt
  have p := lt_trans zero_lt_one p1
  let r : Stamp := {
    a := v.1.val * t.a
    b := v.1.val * t.b
    pos := mul_pos p t.pos
    lt := mul_lt_mul_of_pos_left t.lt p
    t := s.t
    t_pos := s.t_pos
    b_le := (mul_le_mul_of_nonneg_left t.b_le p.le).trans_eq (mul_left_comm _ _ _)
  }
  have pair : u.z.Pairing (lip t) (lip r) (std v.1) 1 := by
    refine ⟨u.lip_live _, u.lip_live _, u.has _, by standardize; decide, ?_, ?_⟩
    all_goals standardize; rw [pow_one]
  have sub : r ≤ s := ⟨Band.subset_iff.mpr ⟨ha,hb⟩, le_rfl⟩
  let R := (s.t - t.t) * Real.log v.1.val / (v.1.val * t.b)
  have R0 : 0 ≤ R :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (Real.log_pos p1).le) (mul_pos p t.pos').le
  have g := transfer u.z pair (u.lip_live s) (lip_mono sub) X.width (u.z.G.ofReal R) (by
    rw [← Scale.res_std]; apply congrArg; standardize; rfl)
  rw [← X.link.base] at h
  rw [ey, ← tile_hot_base]
  refine RC.Heat.Link.rollTest _ ((u.tile s).hot v) _
    (.ofReal _ _) (.ofReal _ _) R0 R0 g h ?_
  rw [ey] at k
  erw [k]
  exact Tower.Lat.zero_mem _

end OAI.NumberTheory.ShaFiniteness.Init.Strip
