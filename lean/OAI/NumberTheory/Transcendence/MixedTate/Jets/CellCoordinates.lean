module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellFrame
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsTaylor

/-!
# Jets in Cayley coordinates

The Lie slice domain maps locally isomorphically to the cell plane. The
transformed jets then detect the parameters of the cell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

attribute [local instance 100] LieRing.ofAssociativeRing
open Groups Exponential.Siegel Matrix Flags Set

variable {g : ℕ}

open Analytic MatrixAnalytic Filter Topology
open scoped Matrix.Norms.Elementwise

variable {H M : Subgroup (GLFlag g)} {ι : Type} [Fintype ι]

structure Parametrizes (H : Subgroup (GLFlag g)) (f : (ι → ℂ) → Mat g) : Prop where
  analytic : AnalyticAt ℂ f 0
  zero : f 0 = 0
  germ : ∀ᶠ v in 𝓝 0, f v ∈ P H
  tangent {z} : z ∈ P H → ∃ v, fderiv ℂ f 0 v = z

section

variable [Domains] [TangentTheory] {F : GLFlag g} {τ : Mat g}

theorem Frame.param (h : Frame τ F) (s : SymGroup H τ) (t : Dom (lieLoc H)) (ht : t.val = τ) :
    let G := inFrame H F
    ∃ (c : Dom (lieLoc H) → Cn (Module.finrank ℂ (P G)))
      (e : Cn (Module.finrank ℂ (P G)) →L[ℂ] Mat g),
      range e = P G ∧ HolIsoAt c t ∧ ∀ᶠ x in 𝓝 t, Moves F⁻¹ x.val (e (c x)) := by
  intro G
  let D := Dom (lieLoc H)
  let V := Cn (Module.finrank ℂ (P G))
  let b : P G ≃ₗ[ℂ] V := (Module.finBasis ℂ (P G)).equivFun
  let e := ((P G).subtype.comp b.symm.toLinearMap).toContinuousLinearMap
  have ei : Function.Injective e := Subtype.val_injective.comp b.symm.injective
  have er : range e = P G := by
    change range (Subtype.val ∘ (⇑b.symm)) = _
    rw [range_comp, b.symm.surjective.range_eq, image_univ]
    exact Subtype.range_val
  obtain ⟨p, hp⟩ := e.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ei)
  have ep {y} (hy : y ∈ Flags.orbit F⁻¹ H τ) : e (p y) = y := by
    rw [h.chart s, ← er] at hy
    obtain ⟨v, rfl⟩ := hy
    rw [show p (e v) = v by exact DFunLike.congr_fun hp v]
  have ha : Admissible F⁻¹ t.val := ht ▸ h.moves.inv.1
  let c : D → V := fun x => p (act F⁻¹ x.val)
  have hc : HolAt c t :=
    (holAt_of_analyticAt (p.toContinuousLinearMap.analyticAt _)).comp
      ((holAt_of_analyticAt (analyticAt_act ha)).comp regAt_subtype_val)
  have hm : ∀ᶠ x in 𝓝 t, Moves F⁻¹ x.val (e (c x)) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually ha.eventually] with x hx
    exact ⟨hx, (ep (by simpa using act_mem_orbit (loc_orbit s x.prop) hx)).symm⟩
  have ct : e (c t) = 0 := hm.self_of_nhds.eq (ht ▸ h.moves.inv)
  refine ⟨c, e, er, ⟨hc, ?_⟩, hm⟩
  let g' : V → Mat _ := fun v => act F (e v)
  have ga : Admissible F (e (c t)) := ct ▸ h.moves.1
  have hg : AnalyticAt ℂ g' (c t) := (analyticAt_act ga).comp (e.analyticAt _)
  have gt : g' (c t) = τ := by simp [g', ct, h.moves.2]
  classical
  let r : V → D := fun v => if h : g' v ∈ loc (lieLoc H) then ⟨g' v,h⟩ else t
  have he : ∀ᶠ v in 𝓝 (c t), Moves F (e v) (r v).val := by
    filter_upwards [(show Tendsto g' (𝓝 (c t)) (𝓝 τ) by rw [← gt]; exact hg.continuousAt).eventually
      (germ s), e.continuous.continuousAt.eventually ga.eventually] with v hv j
    have h1 : e v ∈ Flags.orbit F⁻¹ H τ := by rw [h.chart s, ← er]; exact mem_range_self _
    have h2 := hv.mpr (by simpa using act_mem_orbit h1 j)
    exact ⟨j, by simp [r, h2]; rfl⟩
  have hr : HolAt r (c t) :=
    regAt_subtype.mpr ((holAt_of_analyticAt hg).congr (he.mono fun _ hx => hx.2))
  have ht' : Tendsto r (𝓝 (c t)) (𝓝 t) := by
    have et : r (c t) = t := Subtype.ext (he.self_of_nhds.2.symm.trans (gt.trans ht.symm))
    simpa [ContinuousAt, et] using hr.continuousAt
  refine ⟨r, hr, ?_, ?_⟩
  · filter_upwards [hc.continuousAt.eventually he, hm] with x hx k
    exact Subtype.ext (hx.eq (by simpa using k.inv))
  · filter_upwards [he, ht'.eventually hm] with v hv k
    exact ei (k.eq hv.inv)

theorem Frame.dimension (h : Frame τ F) (s : SymGroup H τ) (t : Dom (lieLoc H)) (ht : t.val = τ) :
    dimAll (P (inFrame H F)) = cdim t := by
  obtain ⟨c, _, _, hc, _⟩ := h.param s t ht
  rw [hc.cdim_eq, (pureDim_cn _ (c t)).cdim_eq, dim_module]

theorem Frame.jet_param (h : Frame τ F) (s : SymGroup H τ)
    (f : (ι → ℂ) → Dom (lieLoc H)) (hf : HolIsoAt f 0) (hf0 : (f 0).val = τ) :
    ∃ u, Parametrizes (inFrame H F) u ∧
      ∀ r, Moves F⁻¹ (invJet f r) (jetMatrix r u) := by
  obtain ⟨c, e, er, hc, hm⟩ := h.param s (f 0) hf0
  obtain ⟨d, hd, de⟩ := (hc.comp hf).exists_chart
  have hm' : ∀ᶠ v in 𝓝 0, Moves F⁻¹ (f v).val (e (d v)) := by
    rw [de]
    exact hf.holAt.continuousAt.eventually hm
  have ad := (d.regAt hd).analyticAt
  refine ⟨e ∘ d, ⟨(e.analyticAt _).comp ad, hm'.self_of_nhds.eq (hf0 ▸ h.moves.inv),
    Eventually.of_forall (fun v => er.le (mem_range_self (d v))), ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨w, rfl⟩ := er.ge hz
    obtain ⟨v, rfl⟩ := (d.fderivEquivC hd).surjective w
    exact ⟨v, DFunLike.congr_fun (e.hasFDerivAt.comp 0 ad.differentiableAt.hasFDerivAt).fderiv v⟩
  · intro r
    have af := (regAt_subtype_val.comp hf.holAt).analyticAt
    change Moves F⁻¹ (jetMatrix r (Subtype.val ∘ f)) _
    refine ⟨(admissible_jetMatrix _ af).mpr hm'.self_of_nhds.1, ?_⟩
    rw [← jetMatrix_act _ af hm'.self_of_nhds.1]
    exact jetMatrix_congr _ (hm'.mono fun _ hx => hx.2)

end

variable {r : ℕ}

section
omit [Fintype ι]

def coeff (v : ι → ℂ) (n : ℕ) (j : FlagJet g ι r) : Mat g :=
  j.map (Jet.line v n)

theorem coeff_zero (v : ι → ℂ) (n : ℕ) : coeff v n (0 : FlagJet g ι r) = 0 :=
  Matrix.ext fun _ _ => map_zero (Jet.line v n)

theorem coeff_ext {j k : FlagJet g ι r}
    (h : ∀ v n, n ≤ r → coeff v n j = coeff v n k) : j = k :=
  Matrix.ext fun i j => Jet.line_ext fun v n hn => congrArg (fun a => a i j) (h v n hn)

theorem coeff_left (v : ι → ℂ) (n) (a : Mat g) (j : FlagJet g ι r) :
    coeff v n (extendM a * j) = a * coeff v n j := by
  ext i l
  simp [coeff, extendM, Matrix.mul_apply, ← Algebra.smul_def]

theorem coeff_right (v : ι → ℂ) (n) (j : FlagJet g ι r) (a : Mat g) :
    coeff v n (j * extendM a) = coeff v n j * a := by
  ext i l
  simp [coeff, extendM, Matrix.mul_apply, ← Algebra.smul_def,
    mul_comm _ (algebraMap _ _ _)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem coeff_mul (v : ι → ℂ) {n} (hn : n ≤ r) (j k : FlagJet g ι r) :
    coeff v n (j * k) =
      ∑ p ∈ Finset.antidiagonal n, coeff v p.1 j * coeff v p.2 k := by
  ext i l
  simp [coeff, Matrix.mul_apply, Jet.line_mul v hn, Matrix.sum_apply]
  exact Finset.sum_comm

end

def ActsTrivially (H : Subgroup (GLFlag g)) (a : GLFlag g) : Prop :=
  ∀ b ∈ H, Moves (b⁻¹ * a * b) (0 : Mat g) 0

theorem ActsTrivially.plane [TangentTheory] {a} (ha : ActsTrivially H a) (h : Graded H)
    {z} (hz : z ∈ P H) : Moves a z z := by
  obtain ⟨b, hb, hv⟩ := mem_orbit_one.mp (h.plane.ge hz)
  change Moves b 0 z at hv
  simpa [mul_assoc] using (hv.mul (ha b hb)).mul hv.inv

theorem ActsTrivially.of_plane [TangentTheory] (h : Graded H) {a}
    (hfix : ∀ z ∈ P H, Moves a z z) : ActsTrivially H a := by
  let u := {b | Moves (b⁻¹ * a * b) (0 : Mat g) 0}
  have hu : ZClosed u :=
    zClosed_act ((regular_id.inv.mul regular_const).mul regular_id) regular_const regular_const
  have hu' : range (bigCell (G := H)) ⊆ u :=
    range_subset_iff.mpr fun p =>
      ((bigCell_moves p).inv.mul (hfix _ ((P H).neg_mem p.1.prop))).mul (bigCell_moves p)
  exact fun _ hb => zClosure_minimal hu' hu (h.cell.dense hb)

namespace Parametrizes

variable {f : (ι → ℂ) → Mat g} (u : Parametrizes H f)
include u

theorem base (r) : (jetMatrix r f).map Jet.constant = 0 :=
  (constant_jetMatrix _ u.analytic).trans u.zero

theorem coeff₀ (r) (v : ι → ℂ) : coeff v 0 (jetMatrix r f) = 0 := by
  rw [← u.base r]; exact Matrix.ext fun _ _ => Jet.line_zero ..

theorem jet₀ : jetMatrix 0 f = 0 := coeff_ext fun v n hn => by
  rw [coeff_zero, Nat.eq_zero_of_le_zero hn, u.coeff₀]

theorem coeff₁ {z} (hz : z ∈ P H) (hr : 1 ≤ r) :
    ∃ v, coeff v 1 (jetMatrix r f) = z := by
  obtain ⟨v, rfl⟩ := u.tangent hz
  refine ⟨v, Matrix.ext fun i j => (linear_jet (u.analytic.matrix_apply i j) v hr).trans ?_⟩
  exact DFunLike.congr_fun (((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp
    0 u.analytic.differentiableAt.hasFDerivAt).fderiv) v

theorem upper_first (y : Mat g) : Moves (upper y) (jetMatrix 1 f) (jetMatrix 1 f) := by
  rw [upper_fix]
  refine coeff_ext fun v n hn => ?_
  rw [coeff_mul v hn, coeff_zero]
  exact Finset.sum_eq_zero fun p hp => by
    rw [coeff_right]
    rw [Finset.mem_antidiagonal] at hp
    rcases (show p.1 = 0 ∨ p.2 = 0 by omega) with e|e <;> simp [e, u.coeff₀]

variable [TangentTheory]

theorem upper_detect (h : StarGraded H) {y} (hy : y ∈ Q H) (hr : 2 ≤ r)
    (hm : Moves (upper y) (jetMatrix r f) (jetMatrix r f)) : y = 0 := by
  refine h.detect hy (fun z hz => ?_)
  obtain ⟨v, rfl⟩ := u.coeff₁ hz (le_trans (by decide) hr)
  have he := congrArg (coeff v 2) ((upper_fix ..).mp hm)
  rw [coeff_zero, coeff_mul _ hr, Finset.sum_eq_single_of_mem (1,1) (by decide), coeff_right] at he
  · exact he
  · intro p hp hne
    rw [coeff_right]
    rw [Finset.mem_antidiagonal] at hp
    have : p.1 = 0 ∨ p.2 = 0 := by
      by_contra! hc; exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rcases this with e|e <;> simp [e, u.coeff₀]

theorem fix (h : Graded H) {a} (ha : ActsTrivially H a) (r) :
    Moves a (jetMatrix r f) (jetMatrix r f) := by
  have hm := u.germ.mono fun _ => ha.plane h
  have had := hm.self_of_nhds.1
  refine ⟨(admissible_jetMatrix _ u.analytic).mpr had, ?_⟩
  rw [← jetMatrix_act _ u.analytic had]
  exact jetMatrix_congr _ (hm.mono fun _ hx => hx.2)

theorem diagonal_detect (h : Graded H) {l} (hl : l ∈ L M)
    (hm : Moves l (jetMatrix 1 f) (jetMatrix 1 f)) : ActsTrivially H l := by
  obtain ⟨a, d, e⟩ := diag_blocks hl
  rw [diag_fix e] at hm
  refine .of_plane h (fun z hz => (diag_fix e _).mpr ?_)
  obtain ⟨v, rfl⟩ := u.coeff₁ hz le_rfl
  have he := congrArg (coeff v 1) hm
  rw [coeff_left, coeff_right] at he
  exact he

variable (h : StarGraded H)
include h

theorem ratio (y) (hy : y ∈ Q H) {l} (hl : l ∈ L M) (hr : 1 ≤ r) :
    Moves (upper y * l) (jetMatrix r f) (jetMatrix r f) ↔
      ActsTrivially H l ∧ (2 ≤ r → y = 0) := by
  constructor
  · intro ha
    have ha' := ha.map (Jet.trunc hr)
    rw [trunc_jetMatrix _ u.analytic] at ha'
    have ht := u.diagonal_detect h.toGraded hl (by simpa using (u.upper_first y).inv.mul ha')
    exact ⟨ht, fun hr' => u.upper_detect h hy hr'
      (by simpa using ha.mul (u.fix h.toGraded ht r).inv)⟩
  · rintro ⟨ht, he⟩
    refine Moves.mul ?_ (u.fix h.toGraded ht r)
    rcases hr.eq_or_lt with rfl|hr
    · exact u.upper_first y
    · rw [he hr, upper_zero]; exact Moves.one _

theorem collision (m : Graded M) (le : M ≤ H) (r : ℕ) (p q : Param M) :
    Moves ((bigCell p)⁻¹ * bigCell q) (jetMatrix r f) (jetMatrix r f) ↔
      p.1 = q.1 ∧
      (1 ≤ r → ActsTrivially H (p.2.1.val⁻¹ * q.2.1.val)) ∧
      (2 ≤ r → p.2.2 = q.2.2) := by
  by_cases hx : p.1 = q.1
  · rw [and_iff_right hx]
    rcases Nat.eq_zero_or_pos r with rfl|hr
    · simp only [u.jet₀, Nat.reduceLeDiff, false_implies, and_self, iff_true]
      let φ := Algebra.ofId ℂ (Jet ι 0)
      simpa using ((bigCell_fix p q).mpr hx).map φ
    obtain ⟨y, hy, e, he⟩ := m.conj_upper p.2.1.prop
      ((Q M).sub_mem q.2.2.prop p.2.2.prop)
    have eq : (bigCell p)⁻¹ * bigCell q = upper y * (p.2.1.val⁻¹ * q.2.1.val) := by
      rw [bigCell_ratio hx, ← e]
      simp [mul_assoc]
    have hy' : y ∈ Q H := h.upper_mem.mp (le (m.upper_mem.mpr hy))
    rw [eq, u.ratio h y hy' (mul_mem (inv_mem p.2.1.prop) q.2.1.prop) hr, he, sub_eq_zero,
      Subtype.val_inj, eq_comm (a := q.2.2), imp_iff_right (show 1 ≤ r from hr)]
  · refine iff_of_false ?_ (fun h => hx h.1)
    intro ha
    have := ha.map Jet.constant
    rw [u.base, bigCell_fix] at this
    exact hx this

theorem lineal (m : Graded M) (le : M ≤ H) {a} (ha : a ∈ M)
    (ht : ActsTrivially H a) : a ∈ L M := by
  have := m.affine
  obtain ⟨p, q, rfl⟩ := m.cell.ratio ha
  obtain ⟨hx, _, hy⟩ := (u.collision h m le 2 p q).mp (u.fix h.toGraded ht 2)
  rw [bigCell_ratio hx, hy le_rfl, sub_self, upper_zero, mul_one]
  exact mul_mem (inv_mem p.2.1.prop) q.2.1.prop

end Parametrizes

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell
