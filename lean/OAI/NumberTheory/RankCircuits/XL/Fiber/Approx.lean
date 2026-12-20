module

public import OAI.NumberTheory.RankCircuits.XL.Silk.Mic
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Orbit
public import OAI.NumberTheory.RankCircuits.Mist.Absolute
public import Mathlib.Topology.Algebra.Ring.Basic

import Mathlib.Analysis.AbsoluteValue.Equivalence

/- This construction uses Mathlib’s weak approximation theorem. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

abbrev AV (F : Type*) [Field F] := AbsoluteValue F ℝ

variable {F : Type*} [Field F]

/-- Nontrivial on K. -/
def Live (K : Span F) (v : AV F) : Prop := ∃ z ∈ K, z ≠ 0 ∧ v z < 1

/-- Agreeing on K with identical scale. -/
def Like (K : Span F) (v w : AV F) : Prop := ∀ ⦃x⦄, x ∈ K → v x = w x

variable {K : Span F} {v w : AV F}

private def stage (h : Safe K) : Subfield F where
  carrier := K
  zero_mem' := zero_mem _
  one_mem' := h.box.one_mem
  add_mem' := add_mem
  mul_mem' := h.box.mul_mem
  neg_mem' := neg_mem
  inv_mem' := h.inv

private def restr (h : Safe K) (v : AV F) : AV (stage h) :=
  v.comp (stage h).subtype.injective

/-- Agreeing after potential rescaling. -/
def Twins (K : Span F) (v w : AV F) := cutBall K v = cutBall K w

lemma Twins.symm (h : Twins K v w) : Twins K w v := Eq.symm h

lemma twins_iff :
    Twins K v w ↔ ∀ ⦃x⦄, x ∈ K → (v x ≤ 1 ↔ w x ≤ 1) := by
  unfold Twins cutBall
  simp only [Set.ext_iff, Set.mem_ofPred_eq]
  exact ⟨fun h x hx => by simpa only [hx, true_and] using h x,
    fun h x => and_congr_right fun hx => h hx⟩

lemma Twins.le (e : Twins K v w) {x} (hx : x ∈ K) :
    v x ≤ 1 ↔ w x ≤ 1 := twins_iff.mp e hx

lemma Twins.lt (e : Twins K v w) (h : Safe K) {x} (hx : x ∈ K) :
    v x < 1 ↔ w x < 1 := by
  mist only [e.le (h.inv hx)]

lemma Twins.unit (e : Twins K v w) (h : Safe K) {x} (hx : x ∈ K) :
    v x = 1 ↔ w x = 1 := by
  mist only [e.le hx, e.lt h hx]

private lemma twins_restr (h : Safe K) :
    Twins K v w ↔ (restr h v).IsEquiv (restr h w) :=
  ⟨fun e => AbsoluteValue.isEquiv_iff_lt_one_iff.mpr fun x => e.lt h x.property,
   fun e => twins_iff.mpr fun x hx => e.le_one_iff (x := ⟨x,hx⟩)⟩

lemma Twins.like (e : Twins K v w) (h : Safe K) {z} (hz : z ∈ K)
    (nz : z ≠ 0) (sm : v z < 1) (eq : v z = w z) : Like K v w := by
  obtain ⟨c, _, p⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp ((twins_restr h).mp e)
  have pow {x} (hx : x ∈ K) : v x ^ c = w x := congrFun p ⟨x,hx⟩
  have hc : c = 1 := (Real.rpow_right_inj (v.pos nz) sm.ne).mp (by rw [pow hz,Real.rpow_one,eq])
  intro x hx
  simpa only [hc,Real.rpow_one] using pow hx

lemma Like.twins (e : Like K v w) : Twins K v w :=
  twins_iff.mpr fun _ hx => by rw [e hx]

lemma Like.symm (e : Like K v w) : Like K w v := fun _ hx => (e hx).symm
lemma Like.trans (e : Like K v w) {u} (h : Like K w u) : Like K v u :=
  fun _ hx => (e hx).trans (h hx)

private lemma weak {ι : Type*} [Finite ι] {v : ι → AV F}
    (h : ∀ i, (v i).IsNontrivial) (sep : Pairwise (fun i j => ¬(v i).IsEquiv (v j)))
    (x : ι → F) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ y, ∀ i, v i (y - x i) < r i := by
  let z (i : ι) := (WithAbs.equiv (v i)).symm (x i)
  have hopen : IsOpen (Set.univ.pi fun i => Metric.ball (z i) (r i)) :=
    isOpen_set_pi (Set.finite_univ) (fun _ _ => Metric.isOpen_ball)
  obtain ⟨y,hy⟩ := (AbsoluteValue.denseRange_algebraMap_pi h sep).exists_mem_open hopen
    ⟨z,fun i _ => Metric.mem_ball_self (hr i)⟩
  refine ⟨y, fun i => ?_⟩
  have hh := Metric.mem_ball.mp (hy i (Set.mem_univ i))
  rw [dist_eq_norm] at hh
  exact hh

/-- Simultaneous approximation over finitely many valuations (counted
up to equivalence). -/
theorem patch (hk : Safe K) {S : Set (AV F)} (fin : (cutBall K '' S).Finite)
    (live : ∀ v ∈ S, Live K v)
    (P : AV F → F → Prop)
    (h : ∀ v ∈ S, ∃ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K, v (y - x) < r →
      ∀ w ∈ S, Twins K v w → P w y) :
    ∃ y ∈ K, ∀ v ∈ S, P v y := by
  obtain ⟨t,mem,get,inj⟩ := samples fin
  choose x hx r hr loc using fun v : t => h v (mem v.property)
  obtain ⟨y,hy⟩ := weak (v := fun v : t => restr hk v) (by
      intro v
      obtain ⟨z,hz,nz,sm⟩ := live v (mem v.property)
      exact ⟨⟨z,hz⟩,fun e => nz (congrArg Subtype.val e), sm.ne⟩)
    (fun v w hn e => hn (Subtype.ext (inj v.property w.property ((twins_restr hk).mpr e))))
    (fun v => ⟨x v,hx v⟩) r hr
  refine ⟨y,y.property,fun v hv => ?_⟩
  obtain ⟨u,hu,e⟩ := get hv
  exact loc ⟨u,hu⟩ y y.property (hy _) v hv e.symm

variable {G : Type*} [Group G] [MulSemiringAction G F]

/-- Transport absolute value by the field action. -/
def slide (g : G) (v : AV F) : AV F :=
  v.comp (MulSemiringAction.toRingHom G F g⁻¹).injective

lemma slide_apply (g : G) (v : AV F) (x : F) :
    slide g v x = v (g⁻¹ • x) := rfl

@[simp] lemma slide_one (v : AV F) : slide (1 : G) v = v :=
  AbsoluteValue.ext fun _ => by simp [slide_apply]

lemma slide_mul (g h : G) (v : AV F) : slide (g*h) v = slide g (slide h v) :=
  AbsoluteValue.ext fun _ => by simp [slide_apply,mul_smul]

@[simp] lemma slide_inv_slide (g : G) (v : AV F) : slide g⁻¹ (slide g v) = v := by
  rw [← slide_mul, inv_mul_cancel, slide_one]

@[simp] lemma slide_slide_inv (g : G) (v : AV F) : slide g (slide g⁻¹ v) = v := by
  rw [← slide_mul, mul_inv_cancel, slide_one]

@[simp] lemma slide_smul (g : G) (v : AV F) (x : F) : slide g v (g • x) = v x := by
  rw [slide_apply, inv_smul_smul]

lemma slide_inv (g : G) (v : AV F) (x : F) : slide g⁻¹ v x = v (g • x) := by
  rw [slide_apply, inv_inv]

lemma slide_na (g : G) (hv : IsNonarchimedean v) : IsNonarchimedean (slide g v) :=
  fun _ _ => by rw [slide_apply,smul_add]; exact hv ..

variable {H : Subgroup G}

lemma Like.slide (e : Like K v w) (stay : Stays H K) {g} (hg : g ∈ H) :
    Like K (slide g v) (slide g w) :=
  fun _ hx => e (stay (H.inv_mem hg) hx)

lemma Rolls.slide_finite (h : Rolls H K) (v : AV F) :
    (cutBall K '' ((fun g : G => slide g v) '' H)).Finite := by
  rw [← Set.image_comp]
  have ff : ((fun g : G => cutBall K (slide g⁻¹ v)) '' H).Finite :=
    h.finite fun g _ k _ e => twins_iff.mpr fun _ hx => by rw [slide_inv,slide_inv,e hx]
  apply ff.subset
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨_, H.inv_mem hg, by simp⟩

section products

variable {ι : Type*} {t : Finset ι} {f : ι → F}

lemma box_prod_mem (h : Box K) (hf : ∀ i ∈ t, f i ∈ K) : ∏ i ∈ t, f i ∈ K :=
  Finset.prod_induction _ (· ∈ K) (fun _ _ => h.mul_mem) h.one_mem hf

lemma prod_abs_le_one (h : ∀ i ∈ t, v (f i) ≤ 1) : v (∏ i ∈ t, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) h

lemma prod_abs_one (h : ∀ i ∈ t, v (f i) = 1) : v (∏ i ∈ t, f i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one h

end products

/-- If two absolute values agree on the invariants, they agree after
transport by some element of the group. Truly a finite stage result. -/
lemma Rolls.conjugate (h : Rolls H K) (hk : Safe K) (stay : Stays H K)
    (nv : IsNonarchimedean v) (nw : IsNonarchimedean w)
    (agree : Like (hush H K) v w) (live : Live (hush H K) v) :
    ∃ g ∈ H, Like K v (slide g w) := by
  let S := ((fun g : G => slide g v) '' H) ∪ ((fun g : G => slide g w) '' H)
  have fin : (cutBall K '' S).Finite := (Set.image_union ..).symm ▸
    (h.slide_finite v).union (h.slide_finite w)
  obtain ⟨z,hz,nz,sm⟩ := live
  have qw : w z = v z := (agree hz).symm
  obtain ⟨hz',qz⟩ := mem_hush.mp hz
  have sz (u) (hu : u ∈ S) : u z = v z := by
    rcases hu with ⟨g,hg,rfl⟩ | ⟨g,hg,rfl⟩ <;> rw [slide_apply,qz (H.inv_mem hg)]
    exact qw
  have alive (u) (hu : u ∈ S) : Live K u := ⟨z,hz',nz,by rw [sz u hu]; exact sm⟩
  obtain ⟨f,hf,r⟩ := patch hk fin alive
    (fun u y => u y ≤ 1 ∧ (u y < 1 ↔ cutBall K v = cutBall K u)) fun u hu => by
      have : Mist.Ultra u := by
        rcases hu with ⟨g,_,rfl⟩ | ⟨g,_,rfl⟩
        · exact ⟨slide_na g nv⟩
        · exact ⟨slide_na g nw⟩
      by_cases e : cutBall K v = cutBall K u
      · refine ⟨0, zero_mem _, 1, zero_lt_one, fun y hy sm' a _ eq => ?_⟩
        rw [← (show cutBall K u = _ from eq), ← eq.le hy, ← eq.lt hk hy]
        rw [sub_zero] at sm'
        exact ⟨sm'.le, iff_of_true sm' e⟩
      · refine ⟨1, hk.box.one_mem, 1, zero_lt_one, fun y hy sm' a _ eq => ?_⟩
        rw [← (show cutBall K u = _ from eq), ← eq.le hy, ← eq.lt hk hy]
        mist only [sm',e]
  obtain ⟨t,mem,quiet⟩ := quiet_product (h.orbit hf)
  let d := ∏ y ∈ t, y
  have hd : d ∈ K := box_prod_mem hk.box fun y hy => by
    obtain ⟨g,hg,rfl⟩ := (mem hy).2
    exact stay hg hf
  have vw : v (f*d) = w (f*d) := agree (mem_hush.mpr ⟨hk.box.mul_mem hf hd,quiet⟩)
  have vf : v f < 1 := (r v (.inl ⟨1,H.one_mem,slide_one _⟩)).2.mpr rfl
  have vd : v d ≤ 1 := prod_abs_le_one fun y hy => by
    obtain ⟨g,hg,rfl⟩ := (mem hy).2
    rw [← slide_inv]
    exact (r _ (.inl ⟨_,H.inv_mem hg,rfl⟩)).1
  by_contra! fail
  have unit (g) (hg : g ∈ H) : slide g w f = 1 := by
    have mem' : slide g w ∈ S := .inr ⟨g,hg,rfl⟩
    obtain ⟨le,lt⟩ := r _ mem'
    apply le.eq_or_lt.resolve_right
    intro sm'
    exact fail g hg (Twins.like (lt.mp sm') hk hz' nz sm (sz _ mem').symm)
  have wf : w f = 1 := by simpa using unit 1 H.one_mem
  have wd : w d = 1 := prod_abs_one fun y hy => by
    obtain ⟨g,hg,rfl⟩ := (mem hy).2
    rw [← slide_inv, unit _ (H.inv_mem hg)]
  mist only [vf,vd,vw,wf,wd]

end OAI.NumberTheory.RankCircuits.XL.Fiber
