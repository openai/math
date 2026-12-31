module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Clip
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Window
public import Mathlib.Algebra.Order.Group.End
import Mathlib.Tactic.Linarith

/-!
# Stabilization of clipped operators

In a lattice with shifts, consider clipped image/preimage operators
commuting with shifts. If the window kernel size eventually stabilizes
at one point, the operator is given (up to clipping) by an automorphism.
See `fc:localu:tight`, `fc:localu:bulk`. We also give the interpolation
inequalities behind §U2.4.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Clip

variable {L : Type*} [Lattice L] [Ranked L] [Window L]
variable {F G : Clip L}

/-- Commutation with shifts. -/
structure Stationary (F : Clip L) : Prop where
  img_roll (t x y) : F.img (roll t x) (roll t y) = roll t (F.img x y)
  pre_roll (t x y) : F.pre (roll t x) (roll t y) = roll t (F.pre x y)

theorem stationary_one : Stationary (1 : Clip L) where
  img_roll t x y := (map_sup (roll t) x y).symm
  pre_roll t x y := (map_inf (roll t) x y).symm

theorem Stationary.mul (hF : F.Stationary) (hG : G.Stationary) : (F*G).Stationary where
  img_roll _ _ _ := by rw [mul_img, hG.img_roll, hF.img_roll, mul_img]
  pre_roll _ _ _ := by rw [mul_pre, hF.pre_roll, hG.pre_roll, mul_pre]

theorem Stationary.img_blend (hF : F.Stationary) (p : Fraction) (x x' y y') :
    F.img (blend p x x') (blend p y y') ≤ blend p (F.img x y) (F.img x' y') := by
  rw [le_blend]
  intro s
  rw [← hF.img_roll, ← hF.img_roll, ← img_sup]
  exact F.img_mono (blend_upper ..) (blend_upper ..)

theorem Stationary.pre_blend (hF : F.Stationary) (p : Fraction) (x x' y y') :
    blend p (F.pre x y) (F.pre x' y') ≤ F.pre (blend p x x') (blend p y y') := by
  rw [blend_le]
  intro s
  rw [← hF.pre_roll, ← hF.pre_roll, ← pre_inf]
  exact F.pre_mono (blend_lower ..) (blend_lower ..)

/-- Window kernel length, extended to negative strikes by slope one. -/
def fee (F : Clip L) (x : L) (t : ℝ) : ℝ :=
  rk (F.pre x (roll t x)) - rk x

/-- Window image length, zero at negative strikes. -/
def pay (F : Clip L) (x : L) (t : ℝ) : ℝ :=
  gap (F.img (roll t x) x) x

theorem pay_eq (F : Clip L) (x t) : F.pay x t = t - F.fee x t := by
  unfold pay fee
  rw [F.gap_img le_rfl le_rfl, gap, inf_eq_right.mpr (F.pre_le ..), rk_roll]
  linarith

theorem Stationary.fee_img (hF : F.Stationary) (x t) :
    F.fee x t = rk x - rk (F.img x (roll (-t) x)) := by
  have h := F.pay_eq x t
  rw [pay, gap_eq, sup_eq_left.mpr (F.le_img ..)] at h
  have hh := hF.img_roll (-t) (roll t x) x
  rw [roll_roll, neg_add_cancel, roll_zero] at hh
  rw [hh,rk_roll]
  linarith

theorem pay_nonneg (F : Clip L) (x t) : 0 ≤ F.pay x t := gap_nonneg ..

theorem fee_le (F : Clip L) (x t) : F.fee x t ≤ t :=
  sub_nonneg.mp (by rw [← F.pay_eq]; exact F.pay_nonneg x t)

theorem fee_mono (F : Clip L) (x) : Monotone (F.fee x) :=
  fun _ _ h => sub_le_sub (rk_mono (F.pre_mono le_rfl (roll_mono h x))) le_rfl

theorem pay_mono (F : Clip L) (x) : Monotone (F.pay x) :=
  fun _ _ h => gap_mono_left (F.img_mono (roll_mono h x) le_rfl) x

@[simp] theorem pay_zero (F : Clip L) (x) : F.pay x 0 = 0 := by simp [pay]

@[simp] theorem fee_zero (F : Clip L) (x) : F.fee x 0 = 0 := by simp [fee]

theorem Stationary.fee_blend (hF : F.Stationary) (p : Fraction) (x y a b) :
    (1-p.val) * F.fee x a + p.val * F.fee y b ≤
    F.fee (blend p x y) ((1-p.val) * a + p.val * b) := by
  have h := rk_mono (hF.pre_blend p x y (roll a x) (roll b y))
  rw [blend_roll, rk_blend] at h
  simp only [fee,rk_blend]
  linarith

/-- `g` realizes the operator as image action. -/
structure Models (F : Clip L) (g : L ≃o L) : Prop extends Stationary F where
  img_eq (x y) : F.img x y = g x ⊔ y

namespace Models
variable {g h : L ≃o L}

theorem one : Models (1 : Clip L) 1 where
  toStationary := stationary_one
  img_eq _ _ := rfl

theorem act_le (hf : F.Models g) (x) : g x ≤ x := by
  rw [← sup_eq_right, ← hf.img_eq, img_self]

theorem pre_eq (hf : F.Models g) (x y) : F.pre x y = g⁻¹ x ⊓ y := by
  apply le_antisymm
  · refine le_inf ?_ (F.pre_le ..)
    rw [← g.le_iff_le, RelIso.apply_inv_self]
    have hv := (F.gc (le_refl x) (F.pre_le x y)).mpr le_rfl
    rw [hf.img_eq] at hv
    exact le_sup_left.trans hv
  · rw [← F.gc le_rfl inf_le_right, hf.img_eq, map_inf, RelIso.apply_inv_self]
    exact sup_le inf_le_left le_rfl

theorem mul (hf : F.Models g) (hh : G.Models h) : (F*G).Models (g*h) where
  toStationary := hf.toStationary.mul hh.toStationary
  img_eq _ _ := by
    rw [mul_img, hh.img_eq, hf.img_eq, map_sup, sup_assoc, sup_eq_right.mpr (hf.act_le _)]
    rfl

theorem unique (hf : F.Models g) (hh : F.Models h) : g = h := by
  ext x
  have v := (hf.img_eq x (g x ⊓ h x)).symm.trans (hh.img_eq ..)
  rwa [sup_eq_left.mpr inf_le_left, sup_eq_left.mpr inf_le_right] at v

theorem gap_map (hf : F.Models g) (x y) : gap (g x) (g y) = gap x y := by
  have v := F.gap_img (inf_le_right (a := g x) (b := g y)) (le_sup_left (a := x) (b := y))
  rwa [hf.img_eq, sup_eq_left.mpr inf_le_left, hf.pre_eq, RelIso.inv_apply_self,
    inf_eq_left.mpr le_sup_right] at v

theorem roll_map (hf : F.Models g) (t x) : g (roll t x) = roll t (g x) := by
  obtain ⟨z,hz⟩ := (roll t).surjective (g (roll t x) ⊓ roll t (g x))
  have v := hf.toStationary.img_roll t x z
  rwa [hf.img_eq, hf.img_eq, map_sup, hz, sup_eq_left.mpr inf_le_left,
    sup_eq_left.mpr inf_le_right] at v

theorem pay (hf : F.Models g) (x t) :
    F.pay x t = gap (roll t (g x)) x := by
  rw [Clip.pay, hf.img_eq, hf.roll_map, gap_eq, gap_eq, sup_assoc, sup_idem]

end Models

/-- Stabilization with bound `a`. -/
def TightAt (F : Clip L) (o : L) (a : ℝ) : Prop :=
  ∀ b, a ≤ b → F.fee o b = F.fee o a

/-- The operator admits a global image action, i.e. it is stationary
and tight somewhere. -/
def Tight (F : Clip L) : Prop := ∃ g, F.Models g

/-- The action of a tight operator on the lattice. -/
def action (F : Clip L) : L ≃o L :=
  have : Nonempty (L ≃o L) := ⟨1⟩
  Classical.epsilon F.Models

theorem Tight.models (hf : F.Tight) : F.Models F.action :=
  have : Nonempty (L ≃o L) := ⟨1⟩
  Classical.epsilon_spec hf

variable {o x : L} {a : ℝ}

theorem Tight.mul (hf : F.Tight) (hg : G.Tight) : (F*G).Tight :=
  ⟨_, hf.models.mul hg.models⟩

theorem Tight.one : Tight (1 : Clip L) := ⟨_, Models.one⟩

theorem Tight.action_mul (hf : F.Tight) (hg : G.Tight) :
    (F*G).action = F.action * G.action :=
  (hf.mul hg).models.unique (hf.models.mul hg.models)

@[simp] theorem action_one : (1 : Clip L).action = 1 :=
  Tight.one.models.unique Models.one

theorem Tight.tightAt_iff (hf : F.Tight) :
    TightAt F o a ↔ roll (-a) o ≤ F.action o := by
  unfold TightAt
  simp only [hf.models.toStationary.fee_img, hf.models.img_eq]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := reach_low o (F.action o)
    have hb := h (max a (-t)) (le_max_left ..)
    have hd : -max a (-t) ≤ t := neg_le.mp (le_max_right ..)
    rw [sup_eq_left.mpr ((roll_mono hd _).trans ht), sub_right_inj] at hb
    exact sup_eq_left.mp (eq_of_le_of_rk_ge le_sup_left hb.ge).symm
  · intro h b hb
    rw [sup_eq_left.mpr ((roll_mono (neg_le_neg hb) _).trans h), sup_eq_left.mpr h]

private theorem TightAt.pre_bound (h : TightAt F o a) (y : L) :
    F.pre o y ≤ roll a o := by
  obtain ⟨t,ht⟩ := reach y o
  have hr := h (max a t) (le_max_left ..)
  unfold fee at hr
  have he := eq_of_le_of_rk_ge (F.pre_mono (le_refl o) (roll_mono (le_max_left a t) o))
    (sub_left_inj.mp hr).le
  refine (F.pre_mono le_rfl (ht.trans (roll_mono (le_max_right a t) o))).trans ?_
  rw [← he]
  exact F.pre_le ..

theorem tightAt_of_pre_bound (h : ∀ y, F.pre o y ≤ roll a o) : F.TightAt o a := by
  intro b hb
  have he := F.pre_clip o (roll b o) (roll a o)
  rw [inf_eq_right.mpr (roll_mono hb _), inf_eq_left.mpr (h _)] at he
  rw [fee, fee, he]

theorem TightAt.of_pre_le (h : G.TightAt o a)
    (hle : ∀ y, F.pre o y ≤ G.pre o y) : F.TightAt o a :=
  tightAt_of_pre_bound fun y => (hle y).trans (h.pre_bound y)

private theorem TightAt.img_bound (h : TightAt F o a) (hs : F.Stationary) (y : L) :
    roll (-a) o ≤ F.img o y := by
  obtain ⟨t,ht⟩ := reach_low o y
  have hb := le_max_left a (-t)
  have hd : -max a (-t) ≤ t := neg_le.mp (le_max_right ..)
  have hr := h _ hb
  rw [hs.fee_img, hs.fee_img, sub_right_inj] at hr
  have he := eq_of_le_of_rk_ge (F.img_mono (le_refl o) (roll_mono (neg_le_neg hb) o)) hr.ge
  refine le_trans ?_ (F.img_mono le_rfl ((roll_mono hd o).trans ht))
  rw [he]
  exact F.le_img ..

private theorem TightAt.has_pre (h : TightAt F o a) (hs : F.Stationary) (x : L) :
    ∃ z, ∀ y, F.pre x y = z ⊓ y := by
  obtain ⟨t,ht⟩ := reach x o
  let v := roll t (roll a o)
  refine ⟨F.pre x v, fun y => ?_⟩
  have hu : F.pre x y ≤ v := by
    obtain ⟨b,rfl⟩ := (roll t).surjective y
    apply le_trans (F.pre_mono ht le_rfl)
    rw [hs.pre_roll]
    exact (roll t).monotone (h.pre_bound b)
  rw [← F.pre_clip, inf_comm v y, F.pre_clip, inf_eq_left.mpr hu]

private theorem TightAt.has_img (h : TightAt F o a) (hs : F.Stationary) (x : L) :
    ∃ z, ∀ y, F.img x y = z ⊔ y := by
  obtain ⟨t,ht⟩ := reach_low o x
  let v := roll t (roll (-a) o)
  refine ⟨F.img x v, fun y => ?_⟩
  have hu : v ≤ F.img x y := by
    obtain ⟨b,rfl⟩ := (roll t).surjective y
    refine le_trans ?_ (F.img_mono ht le_rfl)
    rw [hs.img_roll]
    exact (roll t).monotone (h.img_bound hs b)
  rw [← F.img_clip, sup_comm v y, F.img_clip, sup_eq_left.mpr hu]

theorem Stationary.tight (hs : F.Stationary) (h : F.TightAt o a) : F.Tight := by
  choose f hf using h.has_img hs
  choose g hg using h.has_pre hs
  have adj (x y) : gap (f x) y = gap x (g y) := by
    have hv := F.gap_img (inf_le_right (a := f x) (b := y)) (le_sup_left (a := x) (b := g y))
    rwa [hf, hg, sup_eq_left.mpr inf_le_left, inf_eq_left.mpr le_sup_right] at hv
  have gc : GaloisConnection f g := by
    intro x y
    rw [← gap_eq_zero, adj, gap_eq_zero]
  have f_g (y) : f (g y) = y := by
    obtain ⟨t,ht⟩ := reach y (roll (-a) o)
    let x := roll t o
    have hfx : y ≤ f x := by
      obtain ⟨z,hz⟩ := (roll t).surjective (f x)
      have h0 := ht.trans ((roll t).monotone (h.img_bound hs z))
      rwa [← hs.img_roll, hz, hf, sup_idem] at h0
    have hk := gc.l_u_le y
    refine eq_of_le_of_rk_ge hk ?_
    have e : gap (f x) (f (g y)) = gap (f x) y := by rw [adj, adj, gc.u_l_u_eq_u]
    rw [gap,gap,inf_eq_right.mpr (hk.trans hfx),inf_eq_right.mpr hfx,sub_right_inj] at e
    exact e.ge
  have g_f (x) : g (f x) = x := by
    obtain ⟨t,ht⟩ := reach_low (roll a o) x
    let y := roll t o
    have hgy : g y ≤ x := by
      obtain ⟨z,hz⟩ := (roll t).surjective (g y)
      have h0 := ((roll t).monotone (h.pre_bound z)).trans ht
      rwa [← hs.pre_roll, hz, hg, inf_idem] at h0
    have hk := gc.le_u_l x
    symm
    refine eq_of_le_of_rk_ge hk ?_
    have e : gap (g (f x)) (g y) = gap x (g y) := by rw [← adj, ← adj x, f_g]
    rw [gap_eq,gap_eq,sup_eq_left.mpr (hgy.trans hk),sup_eq_left.mpr hgy,sub_left_inj] at e
    exact e.le
  let e : L ≃o L :=
    { toFun := f
      invFun := g
      left_inv := g_f
      right_inv := f_g
      map_rel_iff' := by
        intro x y
        change f x ≤ f y ↔ x ≤ y
        rw [gc, g_f] }
  exact ⟨e, hs, hf⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Clip
