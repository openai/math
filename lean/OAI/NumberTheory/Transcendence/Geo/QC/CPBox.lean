module

public import OAI.NumberTheory.Transcendence.Geo.QC.Window
public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import OAI.NumberTheory.Transcendence.Geo.QC.Homogeneous
public import OAI.NumberTheory.Transcendence.Geo.Proj.Line

/-!
# Analytic projective space over a polydisk

* Acyclicity on the intersections of the standard cover, via the
  product chart and the Runge vanishing theorem.
* For line bundles with suitable frames, representation of sections
  on these intersections as homogeneous holomorphic functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open Analytic AlgebraicGeometry PSpace

namespace QC.CPBox

open Window Laurent Cech

variable {τ ι : Type} [Fintype τ]

abbrev Y (τ ι : Type) [Fintype τ] := P τ × CP ι
abbrev R (τ ι : Type) [Fintype τ] := HolSheaf (Y τ ι)

def V (τ : Type) [Fintype τ] (i : ι) : Opens (Y τ ι) :=
  ⟨{y | InChart y.2 i}, (CP.isOpen_inChart i).preimage continuous_snd⟩

variable {i : ι} {s : Finset ι} {x : CP ι} {y : Y τ ι}

lemma mem_V : y ∈ V τ i ↔ InChart y.2 i := Iff.rfl

lemma mem : y ∈ inter (V τ) s ↔ ∀ i ∈ s, InChart y.2 i :=
  mem_inter (V τ)

private lemma normVec_ne (hx : InChart x i) {j} :
    normVec i x j ≠ 0 ↔ InChart x j :=
  isUnit_iff_ne_zero.symm.trans (hx.isUnit_normVec_iff _)

private def both (s : Finset ι) : Opens (CP ι) :=
  inter (fun j => ⟨_, CP.isOpen_inChart j⟩) s

private lemma mem_both : x ∈ both s ↔ ∀ j ∈ s, InChart x j := mem_inter _

private lemma target (i : ι) (s : Finset ι) :
    ((CP.chart i).restr (both s)).target =
      (Box.standard {j : {j // j ≠ i} | j.val ∈ s}).domain := by
  rw [RegChart.restr_target, CP.chart_target, Set.univ_inter, CP.coe_chart_symm,
    (both s).isOpen.interior_eq]
  ext v
  rw [Set.mem_preimage, SetLike.mem_coe, mem_both, Box.mem_standard]
  constructor
  · intro h j hj
    rw [← normVec_ofChart_coe v j]
    exact (normVec_ne (inChart_ofChart _ _)).mpr (h j hj)
  · intro h j hj
    by_cases e : j = i
    · exact e.symm ▸ inChart_ofChart i v
    · rw [← normVec_ne (inChart_ofChart i v), normVec_ofChart _ e]
      exact h _ hj

lemma zero_mem_P : (0 : τ → ℂ) ∈ P τ :=
  fun _ => mem_ball_zero_iff.mpr (by simp)

variable [Fintype ι]

lemma acyclic [RungeVanishing] : Good (V τ) (R τ ι).self.ab := by
  classical
  refine ⟨top_unique (fun y _ => Opens.mem_iSup.mpr (exists_inChart y.2)), fun s hs => ?_⟩
  obtain ⟨i,hi⟩ := hs
  let e : Analytic.Chart (Y τ ι) (τ ⊕ {j // j ≠ i} → ℂ) :=
    ((Chart.subtype (P τ : Set (τ → ℂ)) ⟨0,zero_mem_P⟩).prod ((CP.chart i).restr (both s))).trans
      (Chart.ofCLE (ContinuousLinearEquiv.sumPiEquivProdPi ℂ _ _ (fun _ => ℂ)).symm)

  have se : e.source = inter (V τ) s := by
    simp only [e, RegChart.trans_source, Chart.ofCLE_source, Set.preimage_univ, Set.inter_univ,
      RegChart.prod_source, RegChart.restr_source, (both s).isOpen.interior_eq]
    exact Set.ext (fun y => ⟨fun hy => mem.mpr (mem_both.mp hy.2.2),
      fun hy => ⟨by
        erw [Chart.subtype_source, (P τ).isOpen.interior_eq]
        exact y.1.prop, mem.mp hy i hi, mem_both.mpr (mem.mp hy)⟩⟩)

  have te : e.target =
      ((Box.polydisk τ).product (Box.standard {j | j.val ∈ s})).domain := by
    simp only [e, RegChart.trans_target, Chart.ofCLE_target, Set.univ_inter,
      RegChart.prod_target, target]
    have hP := (Chart.subtype_target (P τ : Set (τ → ℂ)) ⟨0, zero_mem_P⟩).trans
      (P τ).isOpen.interior_eq
    erw [hP]
    exact Set.ext fun z => (Box.mem_product (Box.polydisk τ)
      (Box.standard {j : {j : ι // j ≠ i} | j.val ∈ s}) z).symm

  unfold Cech.chart
  rw [← show (⟨e.source, e.open_source⟩ : Opens _) = _ from SetLike.coe_injective se]
  exact RungeVanishing.acyclicOn e (by rw [te]; exact (Box.hasRunge _).some)

end QC.CPBox

namespace LineBundle

open HolRing

variable {X : Type} [TopologicalSpace X] [Plots X]
  (L : LineBundle (HolSheaf X)) {U : Opens X}

/-- Value (totalized by zero). -/
def val (v : L.toMod.Sec U) (x : X) : ℂ :=
  value (A := HolSheaf X x) (v.extend x : HolSheaf X x)

lemma val_apply (v : L.toMod.Sec U) (x : X) (hx : x ∈ U) :
    L.val v x = value (A := HolSheaf X x) (v x ⟨hx⟩ : HolSheaf X x) := by
  rw [val, v.extend_of_mem hx]

lemma ext_val (v w : L.toMod.Sec U) (h : ∀ x ∈ U, L.val v x = L.val w x) : v = w := by
  ext x hx
  rw [← v.extend_of_mem hx.down, ← w.extend_of_mem hx.down]
  obtain ⟨u,hu⟩ := L.exists_frame x
  have un : IsUnit ((u⁻¹).val x) := (u⁻¹).isUnit.map (Pi.evalRingHom _ x)
  refine un.mul_right_inj.mp ?_
  let V : (HolSheaf X).Raw := v.extend
  let W : (HolSheaf X).Raw := w.extend
  change ((u⁻¹).val * V) x = ((u⁻¹).val * W) x
  rw [← (HolSheaf.regAt_values (hu.frame_iff.mp (v.regOn_extend hx.down))).2,
    ← (HolSheaf.regAt_values (hu.frame_iff.mp (w.regOn_extend hx.down))).2]
  apply holGerm_congr
  filter_upwards [U.isOpen.eventually_mem hx.down] with y hy
  rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul]
  exact congrArg (_ * ·) (h y hy)

/-- Values represented by a frame (`u` need only be regular on `U`). -/
def FrameValues (U : Opens X) (g : X → ℂ) : Prop :=
  ∃ u : (HolSheaf X).Rawˣ, L.RegOn U u ∧ ∀ x ∈ U, value (u.val x) = g x

variable {L} {g : X → ℂ}

lemma FrameValues.mono {U' : Opens X} (h : L.FrameValues U g) (e : U' ≤ U) :
    L.FrameValues U' g := by
  obtain ⟨u,r,h⟩ := h
  exact ⟨u, fun _ hx => r (e hx), fun x hx => h x (e hx)⟩

lemma FrameValues.holAt_div (h : L.FrameValues U g)
    (v : L.toMod.Sec U) {x : X} (hx : x ∈ U) :
    HolAt (fun y => L.val v y / g y) x := by
  obtain ⟨u,r,h⟩ := h
  refine (HolSheaf.regAt_values ((r hx).frame_iff.mp (v.regOn_extend hx))).1.congr ?_
  filter_upwards [U.isOpen.eventually_mem hx] with y hy
  have e : value ((u⁻¹).val y) * g y = 1 := by
    rw [← h y hy, ← map_mul, ← Pi.mul_apply, Units.inv_mul, Pi.one_apply, map_one]
  rw [Pi.mul_apply, map_mul, eq_inv_of_mul_eq_one_left e, div_eq_mul_inv, mul_comm]
  rfl

lemma FrameValues.exists_section (h : L.FrameValues U g)
    (a : X → ℂ) (ha : ∀ x ∈ U, HolAt a x) :
    ∃ v : L.toMod.Sec U, ∀ x ∈ U, L.val v x = a x * g x := by
  obtain ⟨u,r,h⟩ := h
  have ra : L.sheets.RegOn U (HolSheaf.germ a * u.val) :=
    fun x hx => (r hx).left_mul (HolSheaf.regAt_germ (ha x hx))
  refine ⟨ra.sec, fun x hx => ?_⟩
  rw [val_apply _ _ _ hx]
  change value (holGerm x a * _) = _
  rw [map_mul, value_holGerm (ha x hx)]
  exact congrArg (a x * ·) (h x hx)

end LineBundle

namespace QC.CPBox

open Window Laurent Cech

variable {τ ι : Type} [Fintype τ]

/-- The raw bundle coordinates in this family are specified by a (not
necessarily continuous) representative vector at each point; its i-th
coordinate to the d-th power gives the i-th frame. -/
structure Frames (L : LineBundle (R τ ι)) (d : ℤ) where
  w : Y τ ι → ι → ℂ
  rep (y) : Rep y.2 (w y)
  value (i) : L.FrameValues (V τ i) (fun y => w y i ^ d)

variable {L : LineBundle (R τ ι)} {d : ℤ} {i : ι} {s : Finset ι} {y : Y τ ι}

namespace Frames

variable (F : Frames L d)

lemma onInter (hi : i ∈ s) : L.FrameValues (inter (V τ) s) (fun y => F.w y i ^ d) :=
  (F.value i).mono (fun _ hy => mem.mp hy i hi)

lemma w_ne (h : InChart y.2 i) : F.w y i ≠ 0 :=
  ((F.rep y).inChart_iff.mp h).ne_zero

lemma w_zone : F.w y ∈ zone s ↔ y ∈ inter (V τ) s :=
  zone_mem.trans ((forall₂_congr fun _ _ =>
    ((F.rep y).inChart_iff.trans isUnit_iff_ne_zero).symm).trans mem.symm)

variable [Nonempty ι]

abbrev Total (τ ι : Type) := (τ → ℂ) × (ι → ℂ)

open Classical in
def pr (q : Total τ ι) : Y τ ι :=
  (if h : q.1 ∈ P τ then ⟨_, h⟩ else ⟨0,zero_mem_P⟩, CP.proj q.2)

variable {q : Total τ ι}

lemma pr_fst (hp : q.1 ∈ P τ) : (pr q).1.val = q.1 := by simp [pr, hp]

lemma hol_pr (hp : q.1 ∈ P τ) (hz : q.2 ≠ 0) : HolAt pr q :=
  RegAt.prodMk (regAt_subtype.mpr (regAt_fst.congr (by
    filter_upwards [((P τ).isOpen.preimage continuous_fst).eventually_mem hp] with v hv
    exact (pr_fst hv).symm)))
    ((CP.regAt_proj hz).comp regAt_snd)

lemma pr_smul (y : Y τ ι) {c : ℂ} (hc : c ≠ 0) :
    pr (y.1.val, c • F.w y) = y :=
  Prod.ext (Subtype.ext (pr_fst y.1.prop)) (CP.proj_of_rep (CP.rep_smul (F.rep y) hc))

lemma exists_coeff (q : Total τ ι) : ∃ c : ℂ, c • F.w (pr q) = q.2 := by
  by_cases hz : q.2 = 0
  · exact ⟨0,(zero_smul ..).trans hz.symm⟩
  obtain ⟨c,hc⟩ := (F.rep (pr q)).exists_unit_smul (CP.rep_proj hz)
  exact ⟨c,hc⟩

def coeff (q : Total τ ι) : ℂ := (F.exists_coeff q).choose

lemma coeff_spec (q : Total τ ι) : F.coeff q • F.w (pr q) = q.2 :=
  (F.exists_coeff q).choose_spec

abbrev Section (L : LineBundle (R τ ι)) (s) :=
  Sec (V τ) L.toMod.ab s

def eval (s) (v : Section L s) (q : Total τ ι) : ℂ :=
  F.coeff q ^ d * L.val v (pr q)

lemma eval_eq (v : Section L s) (y : Y τ ι) {c : ℂ} (hc : c ≠ 0) :
    F.eval s v (y.1.val, c • F.w y) = c ^ d * L.val v y := by
  have e := F.coeff_spec (y.1.val, c • F.w y)
  rw [F.pr_smul y hc] at e
  rw [eval,F.pr_smul y hc, smul_left_injective ℂ (CP.rep_ne_zero (F.rep y)) e]

lemma eval_w (v : Section L s) (y : Y τ ι) :
    F.eval s v (y.1.val, F.w y) = L.val v y := by
  simpa using F.eval_eq v y one_ne_zero

omit [Nonempty ι] in
lemma zone_ne (hs : s.Nonempty) {z} (hz : z ∈ zone s) : z ≠ 0 := by
  obtain ⟨i,hi⟩ := hs
  exact fun e => hz i hi (congrFun e i)

lemma pr_mem (hs : s.Nonempty) (hz : q.2 ∈ zone s) :
    pr q ∈ inter (V τ) s :=
  mem.mpr fun i hi =>
    (CP.rep_proj (zone_ne hs hz)).inChart_iff.mpr (isUnit_iff_ne_zero.mpr (hz i hi))

omit [Nonempty ι] in
lemma exists_repr (hs : s.Nonempty) (p : P τ) (z) (hz : z ∈ zone s) :
    ∃ y ∈ inter (V τ) s, ∃ c : ℂ, c ≠ 0 ∧ y.1 = p ∧ c • F.w y = z := by
  have : Nonempty ι := ⟨hs.choose⟩
  obtain ⟨c,hc⟩ := (F.rep (pr (p.val,z))).exists_unit_smul (CP.rep_proj (zone_ne hs hz))
  exact ⟨_, pr_mem hs hz, c, c.ne_zero, Subtype.ext (pr_fst p.prop), hc⟩

lemma eval_chart (hi : i ∈ s) (v : Section L s) (hz : q.2 ∈ zone s) :
    F.eval s v q = q.2 i ^ d * (L.val v (pr q) / F.w (pr q) i ^ d) := by
  have e : q.2 i = F.coeff q * F.w (pr q) i := congrFun (F.coeff_spec q).symm i
  have ne := (mul_ne_zero_iff.mp (e ▸ hz i hi)).2
  rw [eval, e, mul_zpow]
  field_simp

variable [Fintype ι]

lemma weight (hs : s.Nonempty) (v : Section L s) :
    Weight (P τ) s d (F.eval s v) where
  analytic q h := by
    obtain ⟨i,hi⟩ := hs
    have ha : HolAt (fun z : ℂ => z ^ d) (q.2 i) :=
      holAt_of_analyticAt (analyticAt_id.zpow (h.2 i hi))
    have hb := (F.onInter hi).holAt_div v (pr_mem ⟨i,hi⟩ h.2)
    exact (((ha.comp (g := fun z : ℂ => z ^ d) (x := q) (regAt_snd.apply i)).mul (hb.comp (hol_pr h.1 (zone_ne ⟨i,hi⟩ h.2)))).congr
      ((((Box.standard (s : Set ι)).isOpen.preimage continuous_snd).eventually_mem h.2).mono
        fun _ hz => (F.eval_chart hi v hz).symm)).analyticAt
  scale {p} hp {z} hz {c} hc := by
    obtain ⟨y, -, a, ha, ep, rfl⟩ := F.exists_repr hs ⟨_,hp⟩ z hz
    rw [show p = y.1.val from congrArg Subtype.val ep.symm, F.eval_eq v y ha,
      smul_smul, F.eval_eq v y (mul_ne_zero hc ha), mul_zpow, mul_assoc]

lemma represents (hs : s.Nonempty) (g) (hg : Weight (P τ) s d g) :
    ∃ v : Section L s, ∀ (p : P τ) (z), z ∈ zone s → F.eval s v (p.val,z) = g (p.val,z) := by
  obtain ⟨i,hi⟩ := hs
  have ok {y : Y τ ι} (hy : y ∈ inter (V τ) s) : normVec i y.2 ∈ zone s :=
    fun j hj => (normVec_ne (mem.mp hy i hi)).mpr (mem.mp hy j hj)
  obtain ⟨v,hv⟩ := (F.onInter hi).exists_section
    (fun y => g (y.1.val,normVec i y.2)) fun y hy =>
      (holAt_of_analyticAt (hg.analytic _ ⟨y.1.prop,ok hy⟩)).comp
        ((regAt_subtype_val.comp regAt_fst).prodMk ((CP.regAt_normVec (mem.mp hy i hi)).comp regAt_snd))
  refine ⟨v, fun p z hz => ?_⟩
  obtain ⟨y,hy,c,hc,rfl,rfl⟩ := F.exists_repr ⟨i,hi⟩ p z hz
  rw [F.eval_eq v y hc, hg.scale y.1.prop (F.w_zone.mpr hy) hc, hv y hy]
  congr 1
  rw [mul_comm, ← hg.scale y.1.prop (ok hy) (F.w_ne (mem.mp hy i hi)),
    (F.rep y).smul_normVec (mem.mp hy i hi)]

def model {B : Type} [CommRing B] (sc : B ≃+* HolFunc (P τ))
    (β : B →+* (R τ ι).Sections)
    (hb : ∀ b y, HolRing.value (β b y ()) = sc b y.1)
    (m : Exp ι d → Section L Finset.univ)
    (hm : ∀ e, ∀ y ∈ inter (V τ) Finset.univ, L.val (m e) y = mono e (F.w y)) :
    letI := L.toMod.scalar β
    ChartModel (P τ) (V τ) L.toMod.ab B d m :=
  letI := L.toMod.scalar β
  { scalars := sc
    eval := F.eval
    add v w p z hz := by
      obtain ⟨y,hy,c,hc,rfl,rfl⟩ := F.exists_repr Finset.univ_nonempty p z hz
      rw [F.eval_eq _ y hc,F.eval_eq _ y hc,F.eval_eq _ y hc, ← mul_add]
      congr 1
      erw [L.val_apply _ y hy,L.val_apply _ y hy,L.val_apply _ y hy, ← map_add]
      rfl
    smul a v p z hz := by
      obtain ⟨y,hy,c,hc,rfl,rfl⟩ := F.exists_repr Finset.univ_nonempty p z hz
      rw [F.eval_eq _ y hc,F.eval_eq _ y hc, mul_left_comm (sc a _), ← hb]
      congr 1
      erw [L.val_apply _ y hy,L.val_apply _ y hy, ← map_mul]
      rfl
    restrict_eq {s} _ v p z hz := by
      obtain ⟨y,hy,c,hc,rfl,rfl⟩ := F.exists_repr Finset.univ_nonempty p z hz
      erw [F.eval_eq _ y hc,F.eval_eq _ y hc,L.val_apply _ y hy,
        L.val_apply _ y (anti_inter _ (Finset.subset_univ s) hy)]
      rfl
    weight := F.weight
    represents := F.represents
    separates _ v w h := L.ext_val v w fun y hy => by
      rw [← F.eval_w, ← F.eval_w, h _ _ (F.w_zone.mpr hy)]
    eval_mono e p z hz := by
      obtain ⟨y,hy,c,hc,rfl,rfl⟩ := F.exists_repr Finset.univ_nonempty p z hz
      rw [F.eval_eq _ y hc, hm e y hy, mono_smul _ hc, e.sum] }

end Frames
end QC.CPBox
end OAI.NumberTheory.Transcendence
