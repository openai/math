module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Geometry
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Primitive
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Perturbing a raw surface

McShane-type construction of Lipschitz cocycles with prescribed periods,
dormant near marks. Small ones perturb to genuine raw surfaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Curves (πpath)
open Topology Filter Set

variable {B : Profile} {A : Type*}

section
variable [AddCommGroup A]

/-- Zero cocycle near marked points. -/
def Dormant {B : Profile} (c : Cocycle B.X A) : Prop :=
  ∀ x ∈ B.marks, ∃ U ∈ 𝓝 x, Primitive c U (fun _ => 0)

namespace Dormant

variable {c d : Cocycle B.X A}

lemma zero : Dormant (0 : Cocycle B.X A) := fun _ _ => ⟨_,univ_mem,.zero⟩

lemma add (hc : Dormant c) (hd : Dormant d) : Dormant (c+d) := by
  intro x hx
  obtain ⟨U,hU,hcU⟩ := hc x hx
  obtain ⟨V,hV,hdV⟩ := hd x hx
  refine ⟨_,inter_mem hU hV, ?_⟩
  simpa only [add_zero] using
    (hcU.mono inter_subset_left).add (hdV.mono inter_subset_right)

lemma sum {ι : Type*} (s : Finset ι) {c : ι → Cocycle B.X A}
    (h : ∀ i ∈ s, Dormant (c i)) : Dormant (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (by simp [hi]))

lemma map {A' F : Type*} [AddCommGroup A'] [FunLike F A A'] [AddMonoidHomClass F A A']
    (hc : Dormant c) (φ : F) : Dormant (c.map φ) := by
  intro x hx
  obtain ⟨U,hU,hcU⟩ := hc x hx
  exact ⟨_,hU,by simpa using hcU.map φ⟩

lemma smul {R : Type*} [DistribSMul R A] (hc : Dormant c) (r : R) : Dormant (r • c) := by
  intro x hx
  obtain ⟨U,hU,hcU⟩ := hc x hx
  exact ⟨_,hU,by simpa using hcU.smul r⟩

lemma complex {c d : Cocycle B.X ℝ} (hc : Dormant c) (hd : Dormant d) :
    Dormant (c.complex d) :=
  (hc.map Complex.ofRealHom).add ((hd.map Complex.ofRealHom).smul Complex.I)

end Dormant
end

namespace Raw

/-- Period evaluations controlled by length. -/
def Bound [SeminormedAddCommGroup A] (α : Raw B) (v : Period B A) (a : ℝ) : Prop :=
  ∀ ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y),
    ‖v.ev hx hy p‖ ≤ a * α.length p

variable [Geometry] {α : Raw B} {a : ℝ}

lemma Bound.nonneg [SeminormedAddCommGroup A] {v : Period B A} (h : α.Bound v a) :
    0 ≤ a := by
  obtain ⟨x,y,p,hp,-⟩ := α.exists_sys
  have hpos := (norm_pos_iff.mpr hp.ne).trans_le (α.norm_ev_le_length _)
  exact nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (h hp.source hp.target (.mk p))) hpos

lemma Lip.nonneg [SeminormedAddCommGroup A] {c : Cocycle B.X A} (h : α.Lip c a) : 0 ≤ a :=
  Bound.nonneg (α := α) (v := c.period) (fun _ _ _ _ p => h p)

/-- Perturbation criterion. -/
lemma perturb {c : Cocycle B.X ℂ} (h : α.Lip c a) (ha : a < 1) (hd : Dormant c) :
    IsForm B (α.c + c) := by
  intro x
  by_cases hx : x ∈ B.marks
  · obtain ⟨U,hU,hcU⟩ := hd x hx
    obtain ⟨e,he,hsub,-⟩ := α.centered_disk x hU
    refine ⟨e,he.mem,he.zero,?_⟩
    simpa only [add_zero] using he.prim.add (hcU.mono hsub)
  obtain ⟨U,hU,hL⟩ := α.locally_length_reg hx
  obtain ⟨e,he,hsub,r,hr,ht⟩ := α.centered_disk x hU
  have hs := source_simply e hr ht
  obtain ⟨f,hf⟩ := c.primitive_of_simply hs
  have hef := he.regular hx
  let g (z : ℂ) := z + (f (e.symm z) - f x)
  have hg : ApproximatesLinearOn g
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) e.target ⟨a,h.nonneg⟩ := by
    intro y hy z hz
    obtain ⟨p,hp⟩ := hs.isPathConnected.joinedIn _ (e.map_target hz) _ (e.map_target hy)
    have hp' := range_subset_iff.mpr hp
    have hpL := h (.mk p)
    rw [hf p hp', hL p (hp'.trans hsub), hef p hp', e.right_inv hz, e.right_inv hy] at hpL
    change ‖g y - g z - (y-z)‖ ≤ _
    rw [show g y - g z - (y-z) = f (e.symm y) - f (e.symm z) by unfold g; abel]
    exact hpL
  let d := hg.toOpenPartialHomeomorph g e.target (Or.inr (by simpa)) e.open_target
  refine ⟨e.trans d, ⟨he.mem,e.map_source he.mem⟩, ?_, ?_⟩
  · change e x + (f (e.symm (e x)) - f x) = 0
    rw [e.left_inv he.mem, he.zero, sub_self, add_zero]
  apply ((hef.add (hf.sub_const (f x))).mono inter_subset_left).congr
  intro y hy
  change e y + (f y - f x) = g (e y) ^ _
  rw [B.k_one hx,pow_one]
  simp only [g,e.left_inv hy.1]

/-- Zero on short paths originating at marks suffices for dormancy. -/
lemma dormant_of_short [AddCommGroup A] {c : Cocycle B.X A} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ B.marks, ∀ y (p : πpath x y), α.length p ≤ r → c.ev p = 0) :
    Dormant c := by
  intro x hx
  obtain ⟨U,hU,hL⟩ := α.locally_length x
  obtain ⟨e,he⟩ := α.isForm x
  have hb : { y | ‖e y ^ B.k x‖ < r } ∈ 𝓝 x :=
    ((e.continuousAt he.mem).pow _).norm (gt_mem_nhds (by
      simpa [he.zero,(B.k_pos x).ne']))
  obtain ⟨W, ⟨hW,hwp⟩,hsub⟩ := (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp
    (inter_mem hb (inter_mem he.nhds hU))
  have hc {y} (p : Path x y) (hp : range p ⊆ W) : c.ev (.mk p) = 0 := by
    apply h x hx
    rw [hL p (fun _ hm => (hsub (hp hm)).2.2), he.prim p (fun _ hm => (hsub (hp hm)).2.1)]
    beta_reduce
    rw [he.zero, zero_pow (B.k_pos x).ne', sub_zero]
    exact le_of_lt (hsub (hp p.target_mem_range)).1
  refine ⟨_, hW, fun y z p hp => ?_⟩
  obtain ⟨q,hq⟩ := hwp.joinedIn _ (mem_of_mem_nhds hW) _ (hp p.source_mem_range)
  have hq' := range_subset_iff.mpr hq
  simpa [hc q hq'] using hc (q.trans p) (by rw [Path.trans_range]; exact union_subset hq' hp)

lemma Bound.lift_real {v : Period B ℝ} (h : α.Bound v a) :
    ∃ c, c.period = v ∧ α.Lip c (2*a) ∧ Dormant c := by
  obtain ⟨u,rfl⟩ := v.exists_extension
  obtain ⟨o,ho⟩ := B.nonempty
  have ha := h.nonneg
  let r := α.sys / 4
  have hr : 0 < r := div_pos α.sys_pos (by norm_num)
  let S (y : B.X) : Set ℝ :=
    {s | ∃ x ∈ B.marks, ∃ p : πpath x y,
      s = u.ev p - 2*a * max 0 (α.length p - r)}
  have hne y : (S y).Nonempty :=
    ⟨_,o,ho,.mk (PathConnectedSpace.somePath ..),rfl⟩
  have hprop {y z} (q : πpath y z) (s : ℝ) (hs : s ∈ S y) :
      ∃ t ∈ S z, s + u.ev q - 2*a * α.length q ≤ t := by
    obtain ⟨x,hx,p,rfl⟩ := hs
    refine ⟨_, ⟨_,hx,p.trans q,rfl⟩,?_⟩
    rw [u.trans]
    have hpq : max 0 (α.length (p.trans q) - r) ≤ max 0 (α.length p - r) + α.length q :=
      max_le (add_nonneg (le_max_left ..) (α.length_nonneg q)) (by
        linarith only [α.length_trans p q, le_max_right 0 (α.length p - r)])
    linarith only [mul_le_mul_of_nonneg_left hpq ha]
  -- Saturates at every short path from marks.
  have sat {x y} (hx : x ∈ B.marks) (p : πpath x y) (hp : α.length p ≤ r) :
      IsGreatest (S y) (u.ev p) := by
    refine ⟨⟨_,hx,p,by simp [max_eq_left (sub_nonpos.mpr hp)]⟩, ?_⟩
    rintro _ ⟨z,hz,q,rfl⟩
    have len : α.length (q.trans p.symm) ≤ 2 * max 0 (α.length q - r) := by
      by_cases hpos : 0 < α.length (q.trans p.symm)
      · have t := α.length_trans q p.symm
        rw [α.length_symm] at t
        linarith only [hp,t,α.sys_le_length hz hx hpos, le_max_right 0 (α.length q - r),
          show r = α.sys / 4 from rfl]
      · exact (le_of_not_gt hpos).trans (mul_nonneg (by norm_num) (le_max_left ..))
    have hval := (h hz hx (q.trans p.symm)).trans (mul_le_mul_of_nonneg_left len ha)
    rw [Cocycle.period_ev, u.trans, Cocycle.symm, Real.norm_eq_abs, abs_le] at hval
    linarith only [hval.2]
  have hb y : BddAbove (S y) := by
    let q : πpath y o := .mk (PathConnectedSpace.somePath ..)
    refine ⟨u.ev (.refl o) - u.ev q + 2*a * α.length q, fun s hs => ?_⟩
    obtain ⟨t,ht,hle⟩ := hprop q s hs
    linarith only [hle.trans ((sat ho (.refl o) (by rw [α.length_refl]; exact hr.le)).2 ht)]
  let F y := sSup (S y)
  have Fzero x (hx : x ∈ B.marks) : F x = 0 :=
    (sat hx (.refl x) (by rw [α.length_refl]; exact hr.le)).csSup_eq.trans (by simp)
  refine ⟨u - .cob F, by rw [Cocycle.period_sub,Cocycle.cob_period_zero F Fzero, sub_zero],
    ?_, dormant_of_short (α := α) hr ?_⟩
  · have key {x y} (p : πpath x y) :
        F x ≤ F y - u.ev p + 2*a * α.length p := by
      apply csSup_le (hne x)
      intro s hs
      obtain ⟨t,ht,hle⟩ := hprop p s hs
      have : t ≤ F y := le_csSup (hb y) ht
      linarith only [hle,this]
    intro x y p
    have hl := key p.symm
    rw [Cocycle.symm, α.length_symm] at hl
    rw [Cocycle.sub_ev,Cocycle.cob_ev,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hl,key p]
  · intro x hx y p hp
    have : F y = u.ev p := (sat hx p hp).csSup_eq
    simp [this,Fzero x hx]

lemma Bound.lift {v : Period B ℂ} (h : α.Bound v a) :
    ∃ c, c.period = v ∧ α.Lip c (4*a) ∧ Dormant c := by
  have hr : α.Bound v.re a := by
    intro x y hx hy p
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (h hx hy p)
  have hi : α.Bound v.im a := by
    intro x y hx hy p
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (h hx hy p)
  obtain ⟨r,rp,rl,rd⟩ := hr.lift_real
  obtain ⟨i,ip,il,id⟩ := hi.lift_real
  refine ⟨r.complex i, by simp [rp,ip], ?_, rd.complex id⟩
  intro x y p
  rw [Cocycle.complex_ev]
  exact (norm_add_le ..).trans (by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
    exact (add_le_add (rl p) (il p)).trans (by ring_nf; exact le_rfl))

lemma Bound.realize {v : Period B ℂ} (h : α.Bound v a) (ha : a < 1/4) :
    ∃ β, α.Close β (4*a) ∧ β.period = α.period + v := by
  obtain ⟨c,rfl,hl,hd⟩ := h.lift
  refine ⟨⟨_,perturb hl (by linarith) hd⟩, ?_, rfl⟩
  intro x y p
  change ‖α.c.ev p + c.ev p - _‖ ≤ _
  rw [add_sub_cancel_left]
  exact hl p

/-! ## AGY norm -/

def ratios (α : Raw B) (v : Period B ℂ) : Set ℝ :=
  {r | ∃ (x y : B.X) (p : Path x y) (h : α.Saddle p),
            r = ‖v.ev h.source h.target (.mk p)‖ / ‖α.c.ev (.mk p)‖}

def agy (α : Raw B) (v : Period B ℂ) : ℝ := sSup (α.ratios v)

lemma bound_iff_upper {v : Period B ℂ} :
    α.Bound v a ↔ a ∈ upperBounds (α.ratios v) := by
  constructor
  · rintro h _ ⟨x,y,p,hp,rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr hp.ne), ← PathGeometry.length_straight hp.straight]
    exact h _ _ _
  · intro h
    apply α.period_bound_of_saddle
    intro x y p hp
    rw [← div_le_iff₀ (norm_pos_iff.mpr hp.ne)]
    exact h ⟨x,y,p,hp,rfl⟩

lemma isLUB_agy (α : Raw B) (v : Period B ℂ) : IsLUB (α.ratios v) (α.agy v) := by
  obtain ⟨x,y,p,hp,-⟩ := α.exists_sys
  obtain ⟨a,-,ha⟩ := α.period_bound v
  exact isLUB_csSup ⟨_,x,y,p,hp,rfl⟩ ⟨a,bound_iff_upper.mp ha⟩

lemma bound_agy (α : Raw B) (v : Period B ℂ) : α.Bound v (α.agy v) :=
  bound_iff_upper.mpr (α.isLUB_agy v).1

lemma agy_le_iff {v : Period B ℂ} : α.agy v ≤ a ↔ α.Bound v a :=
  by rw [bound_iff_upper]; exact ⟨fun h _ hx => ((α.isLUB_agy v).1 hx).trans h, fun h => (α.isLUB_agy v).2 h⟩

variable (α) (v w : Period B ℂ)

lemma agy_nonneg : 0 ≤ α.agy v := (α.bound_agy v).nonneg

@[simp] lemma agy_zero : α.agy 0 = 0 :=
  le_antisymm (agy_le_iff.mpr (by intros x y hx hy p; simp)) (α.agy_nonneg 0)

lemma agy_pos (hv : v ≠ 0) : 0 < α.agy v := by
  rw [← not_le,agy_le_iff]
  intro h
  apply hv
  ext x y hx hy p
  simpa using h hx hy p

lemma agy_add_le : α.agy (v+w) ≤ α.agy v + α.agy w := by
  rw [agy_le_iff]
  intro x y hx hy p
  rw [Period.add_ev,add_mul]
  exact (norm_add_le ..).trans (add_le_add (α.bound_agy v hx hy p) (α.bound_agy w hx hy p))

lemma agy_map_le (L : ℂ →L[ℝ] ℂ) : α.agy (v.map L) ≤ ‖L‖ * α.agy v := by
  rw [agy_le_iff]
  intro x y hx hy p
  rw [Period.map_ev,mul_assoc]
  exact (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (α.bound_agy v hx hy p) (norm_nonneg _))

@[simp] lemma agy_smul (z : ℂ) : α.agy (z • v) = ‖z‖ * α.agy v := by
  by_cases hz : z = 0
  · simp [hz]
  have h (w : Period B ℂ) (t : ℂ) : α.agy (t • w) ≤ ‖t‖ * α.agy w := by
    rw [agy_le_iff]
    intro x y hx hy p
    rw [Period.smul_ev,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (α.bound_agy w hx hy p) (norm_nonneg _)
  apply le_antisymm (h v z)
  rw [← le_inv_mul_iff₀ (norm_pos_iff.mpr hz)]
  simpa [hz] using h (z • v) z⁻¹

lemma agy_period : α.agy α.period ≤ 1 := by
  rw [agy_le_iff]
  intro x y hx hy p
  simpa using α.norm_ev_le_length p

variable {α}

lemma agy_displacement {β : Raw B} (h : α.Close β a) :
    α.agy (β.period - α.period) ≤ a :=
  agy_le_iff.mpr (fun _ _ _ _ p => h p)

/-- Length comparison implies AGY norm comparison contravariantly. -/
lemma agy_le_of_length {β : Raw B}
    (h : ∀ {x y} (p : πpath x y), β.length p ≤ a * α.length p) :
    α.agy v ≤ a * β.agy v := by
  rw [agy_le_iff,mul_comm]
  intro x y hx hy p
  rw [mul_assoc]
  exact (β.bound_agy v hx hy p).trans
    (mul_le_mul_of_nonneg_left (h p) (β.agy_nonneg v))

variable (α)

@[simp] lemma agy_neg : α.agy (-v) = α.agy v := by simpa using α.agy_smul v (-1)

def agySeminorm : Seminorm ℂ (Period B ℂ) where
  toFun := α.agy
  map_zero' := α.agy_zero
  add_le' := α.agy_add_le
  neg' := α.agy_neg
  smul' z v := α.agy_smul v z

end Raw

end OAI.NumberTheory.Transcendence.Arcs.Surface
