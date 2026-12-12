module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.HodgeBasic
public import OAI.NumberTheory.Transcendence.Arcs.Surface.FrameAPI
public import OAI.NumberTheory.Transcendence.Arcs.Pairing
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-!
# Lifting and deforming

* Lift periods by smooth forms vanishing near marks, and a lifting section.
* Lip-close deformations (adding such a form with small bounded derivative).
* Frame-coordinate operations.
-/

@[expose] public section
noncomputable section

open Topology Filter Set MeasureTheory

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Analytic
open scoped ComplexConjugate
open Complex (I)

variable {B : Profile}

/-! ## Lifting -/

namespace Raw

lemma lift (α : Raw B) (v : Period B ℂ) :
    ∃ c : Cocycle B.X ℂ, c.period = v ∧ α.Nice c ∧ Dormant c := by
  let := α.plots
  have := α.pureDim.cManifold
  obtain ⟨c,rfl⟩ := v.exists_extension
  have H (x) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f, Primitive c U f ∧
      ∀ y ∈ U, y ∈ B.marks → f y = 0 := by
    obtain ⟨f,U,hU,hf⟩ := α.local_exists c x
    have hN : (B.marks \ {x})ᶜ ∈ 𝓝 x :=
      (B.finite.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨V,hsub,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU hN)
    refine ⟨V,ho,hx,_, (hf.sub_const (f x)).mono (hsub.trans inter_subset_left), ?_⟩
    intro y hy hm
    rw [show y = x from Classical.byContradiction fun h => (hsub hy).2 ⟨hm,h⟩]
    exact sub_self _
  choose U ho hu f hf hz using H
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨_, hu x⟩)
  obtain ⟨p,hp,hsub⟩ := exists_partition isClosed_univ (fun i : I => U i)
    (fun i => ho i) (fun _ hx => by
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hI hx)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩, h⟩)
  let F x := ∑ i : I, (p i x : ℂ) * f i x
  have hl (x) : Local (c - .cob F) (fun y => f x y - F y) x :=
    Local.sub ⟨_, (ho x).mem_nhds (hu x), hf x⟩ (Local.cob ..)
  have key (x) : SmoothAt (fun y => f x y - F y) x ∧
      (x ∈ B.marks → ∀ᶠ y in 𝓝 x, f x y - F y = 0) := by
    have hab (i : I) : ∃ a : ℂ, (x ∈ B.marks → a = 0) ∧ ∀ᶠ y in 𝓝 x,
        (p i y : ℂ) * (f x y - f i y) = (p i y : ℂ) * a := by
      by_cases h : x ∈ U i
      · refine ⟨f x x - f i x,
          fun hx => by rw [hz _ _ (hu x) hx, hz _ _ h hx, sub_self], ?_⟩
        filter_upwards [(hf x).eventually_delta (hf i) ((ho _).mem_nhds (hu x))
            ((ho _).mem_nhds h)] with y hy
        rw [sub_eq_sub_iff_sub_eq_sub.mp hy]
      · refine ⟨0, fun _ => rfl, ?_⟩
        have hn : x ∉ tsupport (p i) := fun hx => h (hsub i hx)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
        simp [hy]
    choose a haz ha using hab
    have he : (fun y => f x y - F y) =ᶠ[𝓝 x] fun y => ∑ i, (p i y : ℂ) * a i := by
      filter_upwards [eventually_all.mpr ha] with y hy
      have hs := p.sum_eq_one (mem_univ y)
      rw [finsum_eq_sum_of_fintype] at hs
      simp_rw [← hy, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
        hs, Complex.ofReal_one, one_mul]
    exact ⟨(RegAt.sum fun i _ => (hp i x).ofReal.mul regAt_const).congr he.symm,
      fun h => by simpa [fun i => haz i h] using! he⟩
  have hr : α.Regular .smooth (c - .cob F) :=
    fun x => (regularAt_iff (hl x)).mpr (key x).1
  refine ⟨_, ?_, hr.nice, fun x hx => ?_⟩
  · rw [Cocycle.period_sub, Cocycle.cob_period_zero, sub_zero]
    intro x hx
    simpa [hz x x (hu x) hx] using ((key x).2 hx).self_of_nhds
  · obtain ⟨V,hV,h⟩ := hl x
    exact ⟨_, inter_mem hV ((key x).2 hx), (h.mono inter_subset_left).congr fun _ hy => hy.2⟩

lemma lift_disjoint (α : Raw B) {v : Period B ℂ} (hv : v.Cusp)
    {d : Cocycle B.X ℂ} (hd : Dormant d) :
    ∃ c : Cocycle B.X ℂ, c.period = v ∧ α.Regular .smooth c ∧
      ∀ x, α.D c x = 0 ∨ α.D d x = 0 := by
  let := α.plots
  have := α.pureDim.cManifold
  let := B.finite.fintype
  obtain ⟨f,rfl⟩ := hv.exists_cob
  let s := {x | Local d (fun _ => 0) x}
  have hs (x : B.marks) : s ∩ (B.marks \ {x.val})ᶜ ∈ 𝓝 (x : B.X) :=
    inter_mem (hd.local_zero x.prop).eventually
      ((B.finite.sdiff).isClosed.isOpen_compl.mem_nhds (by simp))
  choose p hp hsub hc hr he using fun x => exists_bump (hs x)
  let g y := ∑ x : B.marks, (p x y : ℂ) * f x
  have hz (x : B.marks) (y : B.X) (hy : y ∉ s ∩ (B.marks \ {x.val})ᶜ) :
      ∀ᶠ z in 𝓝 y, p x z = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hsub x h))
  have heq (x : B.marks) : g x = f x := by
    unfold g
    rw [Fintype.sum_eq_single x]
    · simp [(he x).self_of_nhds]
    intro y hne
    simp [(hz y x fun h => h.2 ⟨x.prop, fun heq => hne
      (Subtype.ext (Eq.symm (show x.val = y.val from heq)))⟩).self_of_nhds]
  refine ⟨.cob g, ?_, regular_cob_iff.mpr (fun x =>
    RegAt.sum fun i _ => (hp i x).ofReal.mul regAt_const), fun x => ?_⟩
  · apply Period.ext
    intro x y hx hy p
    exact congrArg₂ (· - ·) (heq ⟨y,hy⟩) (heq ⟨x,hx⟩)
  · by_cases hx : x ∈ s
    · exact .inr (α.D_local_zero hx)
    left
    have h : ∀ᶠ y in 𝓝 x, g y = 0 := by
      filter_upwards [eventually_all.mpr (fun i => hz i x (fun he => hx he.1))]
        with y hy
      simp [g, hy]
    exact α.D_local_zero ⟨_, h, (Primitive.cob _ g).congr fun _ hy => hy⟩

/-- Smooth function vanishing precisely on marks (for energy cutoffs). -/
lemma exists_zero_set (α : Raw B) :
    ∃ f : B.X → ℂ, α.Regular .smooth (.cob f) ∧ ∀ x, f x = 0 ↔ x ∈ B.marks := by
  let := α.plots
  have := α.pureDim.cManifold
  have H (x : B.X) : ∃ f : B.X → ℂ, (∀ y, SmoothAt f y) ∧ ∀ y, f y = 0 ↔ y = x := by
    obtain ⟨e,he⟩ := α.isForm x
    obtain ⟨p,hp,hs,-,hr,heq⟩ := exists_bump he.nhds
    let f y := 1 - (p y : ℂ) + I * p y * (e y * conj (e y))
    refine ⟨f, fun y => ?_, fun y => ?_⟩
    · by_cases hy : y ∈ e.source
      · have hw := (α.regAt_chart (centered_chart he) hy).smoothAt
        exact (regAt_const.sub (hp y).ofReal).add
          ((regAt_const.mul (hp y).ofReal).mul (hw.mul hw.conj))
      · have hz : ∀ᶠ z in 𝓝 y, p z = 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hs h))
        exact (regAt_const (c := (1 : ℂ))).congr (hz.mono fun z h => by simp [f, h])
    · constructor
      · intro h
        have hn := congrArg Complex.re h
        simp only [f, Complex.mul_conj] at hn
        have h1 : p y = 1 := by symm; simpa [sub_eq_zero] using hn
        have hy : y ∈ e.source := hs (subset_closure (show p y ≠ 0 by simp [h1]))
        have he0 : e y = 0 := by simpa [f, h1] using h
        exact e.injOn hy he.mem (he0.trans he.zero.symm)
      · rintro rfl
        simp [f, he.zero, heq.self_of_nhds]
  choose f hf he using H
  refine ⟨fun x => ∏ y ∈ B.finite.toFinset, f y x,
    regular_cob_iff.mpr fun x => RegAt.prod fun y _ => hf y x, fun x => ?_⟩
  simp [Finset.prod_eq_zero_iff, he]

end Raw

variable {ι : Type} [Fintype ι] (F : Frame B ι)

/-! ## Frame calculus -/

def Cocycle.realPart (c : Cocycle B.X ℂ) : Cocycle B.X ℂ :=
  (2:ℂ)⁻¹ • (c + star c)

lemma Cocycle.star_realPart (c : Cocycle B.X ℂ) : star c.realPart = c.realPart := by
  simp [realPart, add_comm]

lemma Dormant.realPart {c : Cocycle B.X ℂ} (h : Dormant c) : Dormant c.realPart :=
  (h.add h.star).smul _

namespace Frame

def per : (Cocycle B.X ℂ) →ₗ[ℂ] (ι → ℂ) :=
  F.linear.toLinearMap.comp (Cocycle.periodLinear ℂ)

lemma per_eq (c) : F.per c = F.read c.period := rfl

lemma per_map {H : Type*} [FunLike H ℂ ℂ] [AddMonoidHomClass H ℂ ℂ]
    (c) (g : H) : F.per (c.map g) = g ∘ F.per c :=
  F.read_map g c.period

@[simp] lemma per_star (c) : F.per (star c) = star (F.per c) :=
  F.per_map c conj

@[simp] lemma per_realPart (c : Cocycle B.X ℂ) : F.per c.realPart = vx (F.per c) := by
  simp [Cocycle.realPart, vx_eq]

def tailSpace : Submodule ℂ (ι → ℂ) where
  carrier := {u | (F.read.symm u).Cusp}
  zero_mem' := by simp [Period.Cusp]
  add_mem' := by
    intro a b ha hb x hx p
    rw [symm_read_add, Period.add_ev, ha hx, hb hx, add_zero]
  smul_mem' := by
    intro z a ha x hx p
    rw [symm_read_smul, Period.smul_ev, ha hx, smul_zero]

lemma mem_tail (u) : u ∈ F.tailSpace ↔ (F.read.symm u).Cusp := .rfl

lemma read_mem_tail (v) : F.read v ∈ F.tailSpace ↔ v.Cusp := by
  rw [mem_tail, Equiv.symm_apply_apply]

lemma per_cob_mem_tail (f) : F.per (.cob f) ∈ F.tailSpace :=
  (F.read_mem_tail _).mpr (Period.cusp_cob _)

lemma real_tail : barV F.tailSpace = F.tailSpace := by
  refine barV_eq_self fun u hu => (F.mem_tail _).mpr ?_
  show (F.read.symm (conj ∘ u)).Cusp
  rw [symm_read_comp]
  intro x hx p
  rw [Period.map_ev, ((F.mem_tail _).mp hu) hx, map_zero]

end Frame

namespace Raw

variable {α : Raw B} {c d : Cocycle B.X ℂ}

lemma Nice.realPart (h : α.Nice c) : α.Nice c.realPart :=
  (h.add h.star).smul _

lemma lift_per (α : Raw B) (u) :
    ∃ c : Cocycle B.X ℂ, F.per c = u ∧ α.Nice c ∧ Dormant c := by
  obtain ⟨c,h,hc⟩ := α.lift (F.read.symm u)
  exact ⟨c, by rw [Frame.per_eq, h, Equiv.apply_symm_apply], hc⟩

lemma lift_per_real (α : Raw B) {u} (h : Star.star u = u) :
    ∃ c : Cocycle B.X ℂ, F.per c = u ∧ Star.star c = c ∧ α.Nice c ∧ Dormant c := by
  obtain ⟨c,hc,hn,hd⟩ := α.lift_per F u
  exact ⟨c.realPart, by rw [Frame.per_realPart, hc, vx_real h],
    c.star_realPart, hn.realPart, hd.realPart⟩

/-! ## Perturbations -/

lemma Nice.exists_bound (hc : α.Nice c) (hd : Dormant c) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖α.D c x‖ ≤ M := by
  obtain ⟨x,-,h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc.continuous_D hd).norm.continuousOn
  exact ⟨_, norm_nonneg _, fun _ => h (mem_univ _)⟩

lemma Nice.lip [Geometry] (hc : α.Nice c) (hd : Dormant c) {M : ℝ} (M0 : 0 ≤ M)
    (hb : ∀ x, ‖α.D c x‖ ≤ M) : α.Lip c M := by
  apply α.lip_of_local M0
  intro x
  by_cases hx : x ∈ B.marks
  · obtain ⟨U,hu,h⟩ := hd x hx
    refine ⟨U,hu,fun y p hp => ?_⟩
    rw [h p hp]
    simpa using mul_nonneg M0 (α.length_nonneg (.mk p))
  obtain ⟨f,U,hu,hf⟩ := α.local_exists c x
  obtain ⟨w,hw,hs,r,_,ht⟩ := α.centered_disk x
    (inter_mem hu (B.finite.isClosed.isOpen_compl.mem_nhds hx))
  have hd' (z) (hz : z ∈ w.target) :
      HasFDerivWithinAt (f ∘ w.symm) (α.D c (w.symm z)) w.target z := by
    have h := w.open_source.mem_nhds (w.map_target hz)
    exact (hc.chart w hz (hs (w.map_target hz)).2
      ⟨_, h, hf.mono (hs.trans inter_subset_left)⟩ ⟨_, h, hw.regular hx⟩).hasFDerivWithinAt
  refine ⟨_,hw.nhds, fun y p hp => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (α.norm_ev_le_length _) M0)
  rw [hf p ((hp.trans hs).trans inter_subset_left), hw.regular hx p hp]
  have hy := hp p.target_mem_range
  simpa only [Function.comp_apply, w.left_inv hw.mem, w.left_inv hy] using
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd' (fun _ _ => hb _)
      (ht.symm ▸ convex_ball _ _) (w.map_source hw.mem) (w.map_source hy)

structure Deform (α β : Raw B) : Prop where
  nice : α.Nice β.c
  small (x) : ‖α.D β.c x - α.D α.c x‖ ≤ 1/16
  close : α.Close β (1/16)

variable {β γ : Raw B}

lemma Deform.bound (h : α.Deform β) (x) : ‖α.D β.c x‖ ≤ 2 := by
  by_cases hx : x ∈ B.marks
  · simp [D_mark hx]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add_left (h.small x) _).trans ?_)
  rw [α.D_self hx, ContinuousLinearMap.norm_id]
  norm_num

section
variable [Geometry]

lemma Nice.deform (hc : α.Nice c) (hd : Dormant c)
    {ε : ℝ} (h0 : 0 ≤ ε) (hs : ε ≤ 1/16) (h : ∀ x, ‖α.D c x‖ ≤ ε) :
    ∃ β : Raw B, β.c = α.c + c ∧ α.Deform β ∧ α.Close β ε := by
  have hl := hc.lip hd h0 h
  let β : Raw B := ⟨_, perturb hl (hs.trans_lt (by norm_num)) hd⟩
  have he : β.c = α.c + c := rfl
  have hcl : α.Close β ε := by
    intro x y p
    rw [he, Cocycle.add_ev, add_sub_cancel_left]
    exact hl p
  exact ⟨β, he, ⟨α.nice_self.add hc, fun x => by
    rw [he, α.nice_self.D_add hc, add_sub_cancel_left]
    exact (h x).trans hs, close_mono hcl hs⟩, hcl⟩

lemma Nice.eventually_deform (hc : α.Nice c) (hd : Dormant c) :
    ∀ᶠ t : ℂ in 𝓝 0, ∃ β : Raw B, β.c = α.c + t • c ∧ α.Deform β := by
  obtain ⟨M,hM,h⟩ := hc.exists_bound hd
  have hcon : ContinuousAt (fun t : ℂ => ‖t‖ * M) 0 := by fun_prop
  filter_upwards [hcon.eventually (eventually_le_nhds
    (show ‖(0:ℂ)‖ * M < 1/16 by norm_num))] with t ht
  have hb (x) : ‖α.D (t • c) x‖ ≤ 1/16 := by
    rw [hc.D_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)).trans ht
  obtain ⟨β,hβ,hD,-⟩ := (hc.smul t).deform (hd.smul t) (by norm_num) le_rfl hb
  exact ⟨β,hβ,hD⟩

lemma Deform.equivalent (h : α.Deform β) (h' : α.Deform γ) (he : β.period = γ.period) :
    ∃ e : Remark B, e.Neutral ∧ e • γ = β := by
  obtain ⟨e,hen,hs⟩ := local_uniqueness
    (close_trans (close_symm h.close (by norm_num)) h'.close)
    (by norm_num) he.symm
  exact ⟨e,hen,(e.sends_iff ..).mp hs⟩

lemma Deform.vol (h : α.Deform β) :
    α.vol ≤ ENNReal.ofReal ((2:ℝ)^2) • β.vol :=
  Measure.le_iff.mpr fun s _ => α.vol_le_d (by norm_num) (fun x y => by
    linarith [d_ge_close h.close x y, α.d_nonneg x y]) s

end

/-! ## Section of periods -/

lemma nice_sum {I : Type*} {s : Finset I} {f : I → Cocycle B.X ℂ}
    (h : ∀ i ∈ s, α.Nice (f i)) :
    α.Nice (∑ i ∈ s, f i) ∧
      ∀ x, α.D (∑ i ∈ s, f i) x = ∑ i ∈ s, α.D (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nice_zero]
  | @insert i s hi ih =>
    obtain ⟨hn, he⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hn' := h i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi]
    exact ⟨hn'.add hn, fun x => by rw [hn'.D_add hn, he x, Finset.sum_insert hi]⟩

lemma regularAt_sum {I : Type*} {s : Finset I} {f : I → Cocycle B.X ℂ} {k : Reg} {x}
    (h : ∀ i ∈ s, α.RegularAt k (f i) x) :
    α.RegularAt k (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regularAt_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

structure Section (α : Raw B) (F : Frame B ι) where
  lift : (ι → ℂ) →ₗ[ℂ] Cocycle B.X ℂ
  per (u) : F.per (lift u) = u
  nice (u) : α.Nice (lift u)
  dormant (u) : Dormant (lift u)
  U : Set B.X
  nhds {x} : x ∈ B.marks → U ∈ 𝓝 x
  near (u) {x} : x ∈ U → α.RegularAt .hol (lift u) x
  K : ℝ
  nonneg : 0 ≤ K
  bound (u x) : ‖α.D (lift u) x‖ ≤ K * ‖u‖

lemma nonempty_section (α : Raw B) : Nonempty (Section α F) := by
  classical
  choose b hp hn hd using fun i => α.lift_per F (Pi.single i 1)
  choose M hM hb using fun i => (hn i).exists_bound (hd i)
  let U := {x | ∀ i, α.RegularAt .hol (b i) x}
  let L : (ι → ℂ) →ₗ[ℂ] Cocycle B.X ℂ :=
    { toFun := fun u => ∑ i, u i • b i
      map_add' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [mul_smul, Finset.smul_sum] }
  refine ⟨⟨L, ?_, fun u => (nice_sum (fun i _ => (hn i).smul (u i))).1,
    fun u => Dormant.sum _ (fun i _ => (hd i).smul _), U, ?_,
    fun u _ h => regularAt_sum (fun i _ => (h i).smul _),
    ∑ i, M i, Finset.sum_nonneg (fun i _ => hM i), ?_⟩⟩
  · intro u
    funext j
    simp [L, hp, Finset.sum_apply, Pi.single_apply]
  · intro x hx
    exact eventually_all.mpr (fun i => (regularAt_of_dormant (hd i) hx).eventually)
  · intro u x
    change ‖α.D (∑ i, u i • b i) x‖ ≤ _
    rw [(nice_sum (fun i _ => (hn i).smul (u i))).2 x, mul_comm, Finset.mul_sum]
    refine norm_sum_le_of_le _ (fun i _ => ?_)
    rw [(hn i).D_smul, norm_smul]
    exact mul_le_mul (norm_le_pi_norm u i) (hb i x) (norm_nonneg _) (norm_nonneg _)

end Raw

namespace Realization

variable {C : T.Cone} (r : Realization B C) {α : Raw B}

lemma period_per : C.p (r.q α) = r.frame.per α.c := r.period α

/-- Every nearby point has a representative given by the chosen section. -/
lemma eventually_section [Geometry] (S : Raw.Section α r.frame) :
    ∀ᶠ x in 𝓝 (r.q α), ∃ β, α.Deform β ∧ r.q β = x ∧
      β.c = α.c + S.lift (C.p x - C.p (r.q α)) := by
  obtain ⟨U,hu,hα,hinj⟩ := C.p_local.isLocallyInjective (r.q α)
  have he : ∀ᶠ x in 𝓝 (r.q α), x ∈ U := hu.mem_nhds hα
  obtain ⟨ε,hε,hs⟩ := (r.eventually_iff _).mp he
  have ht : ContinuousAt (fun x => S.K * ‖C.p x - C.p (r.q α)‖) (r.q α) := by
    have := C.p_local.continuous; fun_prop
  have hm := lt_min hε (show 0 < (1/16:ℝ) by norm_num)
  filter_upwards [he, ht.eventually (eventually_le_nhds
    (show S.K * ‖C.p (r.q α) - C.p (r.q α)‖ < min ε (1/16) by simpa using hm))]
    with x hx ht
  let u := C.p x - C.p (r.q α)
  obtain ⟨β,hβ,hD,hcl⟩ := (S.nice u).deform (S.dormant u) hm.le
    (min_le_right ..) (fun y => (S.bound u y).trans ht)
  refine ⟨β,hD,hinj (hs β (Raw.close_mono hcl (min_le_left ..))) hx ?_, hβ⟩
  rw [r.period_per, hβ, map_add, S.per, ← r.period_per]
  exact add_sub_cancel _ _

lemma eventually_deform [Geometry] (α : Raw B) :
    ∀ᶠ x in 𝓝 (r.q α), ∃ β, α.Deform β ∧ r.q β = x := by
  obtain ⟨S⟩ := α.nonempty_section r.frame
  filter_upwards [r.eventually_section S] with x hx
  obtain ⟨β,hD,rfl,-⟩ := hx
  exact ⟨β,hD,rfl⟩

end Realization

end OAI.NumberTheory.Transcendence.Arcs.Surface
