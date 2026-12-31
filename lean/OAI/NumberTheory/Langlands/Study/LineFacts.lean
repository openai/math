module

public import OAI.NumberTheory.Langlands.Study.StudyLine
import OAI.NumberTheory.Langlands.BLine.Dirichlet

/-!
# The line is admissible

We present any box in the `id`-regular part of any study as a gaugeable
star via scalar dilation. If moreover the study germs at a point are
line germs, the approximation and expansion requirements follow here.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Study

open BLine Filter Polynomial Set Topology

variable {K : Type*} [NontriviallyNormedField K]

private def core (b : Box K) : Set (BLine K) :=
  {x | x b.outer.c < b.outer.r ∧ ∀ d ∈ b.holes, d.r < x d.c}

private theorem core_sub (b : Box K) : core b ⊆ interior b.set := by
  refine interior_maximal (fun x h ↦ ⟨h.1.le, fun d hd ↦ (h.2 d hd).le⟩) ?_
  simp only [core, ofPred_and, ofPred_forall]
  exact (isOpen_lt (continuous_eval _) continuous_const).inter
    (isOpen_biInter_finset fun _ _ ↦ isOpen_lt continuous_const (continuous_eval _))

section

variable [IsUltrametricDist K] {S : Study K}

private theorem dil_approx (A : S.Star) {a : K} (ha : a ≠ 0)
    (hz : ∀ x, A.z x = a * x) {f} (hf : ApproxOn (poly K) (pt ⁻¹' A.dom.set) f) :
    A.Approx f := by
  intro ε hε
  obtain ⟨g, ⟨m, p, hp, q, hq, c, hc, h⟩, hg⟩ := hf ε hε
  obtain ⟨P, rfl⟩ := mem_poly.mp hp
  obtain ⟨Q, rfl⟩ := mem_poly.mp hq
  let r := C a⁻¹ * X
  refine ⟨m, C (P.comp r), C (Q.comp r), g, c, hc, fun x hx ↦ ⟨hg x hx, ?_⟩⟩
  simpa [baseEval, hz, r, ha] using h x hx

private theorem dil_gauged [IsAlgClosed K] (A : S.Star) {a : K}
    (ha : a ≠ 0) (hz : ∀ x, A.z x = a * x) : A.Gauged := by
  intro f hf
  obtain ⟨c, n, d, m, hd, he⟩ := hf.exists_sum
  refine ⟨c, n, m, fun i x ↦ x - (d i).c, fun i ↦
    ⟨dil_approx A ha hz (perfOn_mem ?_).approx, (d i).r, (d i).pos, fun x hx ↦ ?_⟩, ?_⟩
  · exact (poly K).sub_mem id_mem_poly ((poly K).algebraMap_mem _)
  · rw [← dist_eq_norm_sub]
    exact hx.2 _ (hd i)
  · intro x hx
    rw [← (hf _ hx).extend_pt]
    simpa only [pt_apply, dist_eq_norm_sub] using he _ hx

end

section Dilation

variable {a : K}

private theorem dist_mul (a x y : K) : dist (a * x) (a * y) = ‖a‖ * dist x y := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, ← mul_sub, norm_mul]

private def dil (ha : a ≠ 0) (x : BLine K) : BLine K where
  toFun c := ‖a‖ * x (a⁻¹ * c)
  nonneg c := mul_nonneg (norm_nonneg _) (x.nonneg _)
  le_max c d := by
    refine (mul_le_mul_of_nonneg_left (x.le_max _ (a⁻¹ * d)) (norm_nonneg _)).trans ?_
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), ← dist_mul]
    simp [ha]
  dist_le c d := by
    rw [← mul_max_of_nonneg _ _ (norm_nonneg _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (x.dist_le _ _) (norm_nonneg _))
    rw [← dist_mul]
    simp [ha]

private lemma dil_apply (ha : a ≠ 0) (x : BLine K) (c : K) :
    dil ha x (a * c) = ‖a‖ * x c := by simp [dil, ha]

private def dilH (ha : a ≠ 0) : BLine K ≃ₜ BLine K where
  toFun := dil ha
  invFun := dil (inv_ne_zero ha)
  left_inv _ := BLine.ext fun _ ↦ by simp [dil, ha]
  right_inv _ := BLine.ext fun _ ↦ by simp [dil, ha]
  continuous_toFun := BLine.continuous_iff.mpr fun _ ↦ continuous_const.mul (continuous_eval _)
  continuous_invFun := BLine.continuous_iff.mpr fun _ ↦ continuous_const.mul (continuous_eval _)

private theorem dil_box (ha : a ≠ 0) (b : Box K) :
    ∃ d : Box K, d.outer.r = ‖a‖ * b.outer.r ∧ d.outer.c = a * b.outer.c ∧
      (dil ha) ⁻¹' d.set = b.set ∧ MapsTo (dil ha) (core b) (core d) := by
  classical
  have pos := norm_pos_iff.mpr ha
  let f (d : Disk K) : Disk K :=
    ⟨a * d.c, ‖a‖ * d.r, mul_pos pos d.pos, by
      obtain ⟨z, hz⟩ := d.strict
      exact ⟨a * z, by rw [norm_mul, hz]⟩⟩
  let d : Box K :=
    { outer := f b.outer
      holes := b.holes.image f
      inside := by
        intro e he₀
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he₀
        simpa [f, dist_mul, pos] using b.inside e he
      sep := by
        intro e he₀ g hg₀
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he₀
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg₀
        intro hn
        simpa [f, dist_mul, pos] using b.sep e he g hg (ne_of_apply_ne _ hn) }
  refine ⟨d, rfl, rfl, ?_, ?_⟩
  · ext x
    simp [d, f, Box.set, dil_apply, pos]
  · intro x hx
    simpa [d, f, core, dil_apply, pos] using hx

variable [IsUltrametricDist K] [IsAlgClosed K] {S : Study K}

private theorem present (b : Box K) (hb : b.set ⊆ S.region) (hi : S.RegOn b.set id) :
    ∃ A : S.Star, A.dom = b ∧ MapsTo A.proj (core b) (core A.base) ∧
      A.Gauged ∧ (∀ f, ApproxOn (poly K) (pt ⁻¹' b.set) f → A.Approx f) := by
  obtain ⟨a, ha, hr, hc⟩ :
      ∃ a : K, a ≠ 0 ∧ ‖a‖ * b.outer.r ≤ 1 ∧ ‖a‖ * ‖b.outer.c‖ ≤ 1 := by
    have sm (r : ℝ) : ∀ᶠ a : K in 𝓝[≠] 0, ‖a‖ * r < 1 :=
      mem_nhdsWithin_of_mem_nhds <|
      (show IsOpen {a : K | ‖a‖ * r < 1} from
        isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds
        (show ‖(0 : K)‖ * r < 1 by simp)
    obtain ⟨a, ha, hr, hc⟩ := ((show ∀ᶠ a : K in 𝓝[≠] 0, a ≠ 0 from self_mem_nhdsWithin).and
      ((sm b.outer.r).and (sm ‖b.outer.c‖))).exists
    exact ⟨a, ha, hr.le, hc.le⟩
  obtain ⟨d, hdr, hdc, hd, hm⟩ := dil_box ha b
  have pt_eq (x : K) : dil ha (pt x) = pt (a * x) := BLine.ext fun _ ↦ by
    simp [dil, ← dist_mul, ha]
  let A : S.Star :=
    { dom := b
      region := hb
      base := d
      outer_le := hdr ▸ hr
      center_le := by rw [hdc, norm_mul]; exact hc
      z := (a * ·)
      u := fun _ ↦ 0
      reg_z := (regOn_const a).mul hi
      reg_u := regOn_const _
      proj := dil ha
      continuous_proj := (dilH ha).continuous.continuousOn
      proj_pt := fun x _ ↦ pt_eq x
      maps_proj := fun _ hx ↦ hd.ge hx
      proj_bd := fun {x} _ ↦ by
        change x ∈ (dilH ha) ⁻¹' (d.bd : Set _) ↔ x ∈ (b.bd : Set _)
        change (dilH ha) ⁻¹' d.set = _ at hd
        rw [← Box.frontier_set, Homeomorph.preimage_frontier, hd, Box.frontier_set]
      F := X
      coeff_le := fun i j ↦ by
        rw [coeff_X]
        split <;> simp [coeff_one]
        split <;> simp
      monic := monic_X
      degree_pos := by simp
      equation := by simp [baseEval]
      surj := by
        intro x u hx hu
        have := mul_inv_cancel_left₀ ha x
        refine ⟨a⁻¹ * x, ?_, this, by simpa [baseEval] using hu.symm⟩
        rwa [← hd, mem_preimage, pt_eq, this]
      inj := fun _ _ h _ ↦ mul_left_cancel₀ ha h
      deriv_bound := ⟨1, one_pos, by simp [baseEval]⟩
      open_z := fun x _ ↦ ((Homeomorph.mulLeft₀ a ha).map_nhds_eq x).ge }
  exact ⟨A, rfl, hm, dil_gauged A ha (fun _ ↦ rfl), fun _ ↦ dil_approx A ha (fun _ ↦ rfl)⟩

end Dilation

private theorem widen [IsAlgClosed K] (b : Box K) {U} (hU : IsOpen U) (h : b.set ⊆ U) :
    ∃ d : Box K, b.set ⊆ core d ∧ d.set ⊆ U := by
  classical
  let C : Set (ℝ × BLine K) :=
    {p | p.2 b.outer.c ≤ b.outer.r + p.1 ∧ ∀ e ∈ b.holes, e.r - p.1 ≤ p.2 e.c}
  have hC : IsClosed C := by
    simp only [C, ofPred_and, ofPred_forall]
    refine (isClosed_le ?_ (continuous_const.add continuous_fst)).inter
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_const.sub continuous_fst) ?_) <;>
      exact (continuous_eval _).comp continuous_snd
  let D := {x : BLine K | x b.outer.c ≤ b.outer.r + 1} \ U
  have hD : IsCompact D := (compact_eval_le _ _).diff hU
  have h0 : {0} ×ˢ D ⊆ Cᶜ := by
    rintro ⟨t, x⟩ ⟨(rfl : t = 0), -, hn⟩ hx
    exact hn (h (by simpa [Box.set, C] using hx))
  obtain ⟨A, B, hA, -, hz, hB, hs⟩ := generalized_tube_lemma isCompact_singleton hD
    hC.isOpen_compl h0
  obtain ⟨δ, δ0, δA, δ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ∈ A ∧ δ < 1 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ∈ A ∧ δ < 1 from
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (inter_mem (hA.mem_nhds (hz rfl)) (gt_mem_nhds one_pos)))).exists
  obtain ⟨s, sc, sr, sr'⟩ := Disk.exists_between b.outer.c b.outer.pos.le
    (lt_add_of_pos_right _ δ0)
  choose f fc fr fr' using fun e : Disk K ↦ Disk.exists_between e.c (le_max_left _ _)
    (max_lt e.pos (sub_lt_self e.r δ0))
  let d : Box K :=
    { outer := s
      holes := b.holes.image f
      inside := by
        intro e he₀
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he₀
        rw [fc, sc]
        exact ⟨(b.inside _ he).1.trans sr.le, (fr' e).le.trans ((b.inside _ he).2.trans sr.le)⟩
      sep := by
        intro e he₀ g hg₀
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he₀
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg₀
        intro hn
        rw [fc, fc]
        exact (fr' e).le.trans (b.sep e he g hg (ne_of_apply_ne _ hn)) }
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    simp only [core, d, sc, mem_ofPred_eq, Finset.forall_mem_image, fc]
    exact ⟨hx.1.trans_lt sr, fun e he ↦ (fr' e).trans_le (hx.2 e he)⟩
  · intro x hx
    simp only [d, Box.set, sc, mem_ofPred_eq, Finset.forall_mem_image, fc] at hx
    have hc : (δ, x) ∈ C :=
      ⟨hx.1.trans sr'.le, fun e he ↦ (le_max_right ..).trans ((fr e).le.trans (hx.2 he))⟩
    by_contra hn
    exact hs ⟨δA, hB ⟨hc.1.trans (by dsimp; gcongr), hn⟩⟩ hc

variable [IsUltrametricDist K] [IsAlgClosed K] {S : Study K}

private theorem expandable_of_reg (b : Box K) (hb : b.set ⊆ S.region)
    (hi : S.RegOn b.set id) : S.Expandable b := by
  intro V hV h
  let U := V ∩ S.region ∩ {x | id ∈ S.germ x}
  have sub : b.set ⊆ interior U := fun _ hx ↦ mem_interior_iff_mem_nhds.mpr
    (inter_mem (inter_mem (hV.mem_nhds (h hx)) (S.isOpen_region.mem_nhds (hb hx)))
      (S.eventually_germ (hb hx) (hi _ hx)))
  obtain ⟨d, hc, hs⟩ := widen b isOpen_interior sub
  have hs' := hs.trans interior_subset
  obtain ⟨A, rfl, hm, -⟩ := present (S := S) d (fun _ hx ↦ (hs' hx).1.2)
    (fun _ hx ↦ (hs' hx).2)
  exact ⟨A, fun _ hx ↦ (hs' hx).1.1, hc.trans (core_sub _), fun _ hx ↦ hm (hc hx)⟩

private theorem spot_of_le (x : BLine K) (hx : x ∈ S.region) (hi : id ∈ S.germ x)
    (hle : S.germ x ≤ (line K).germ x) : S.Spot x := by
  have pick (U) (hU : U ∈ 𝓝 x) :
      ∃ b : Box K, b.set ∈ 𝓝 x ∧ b.set ⊆ U ∧ b.set ⊆ S.region ∧ S.RegOn b.set id := by
    obtain ⟨b, hx, hs⟩ := exists_box (inter_mem hU (inter_mem (S.isOpen_region.mem_nhds hx)
      (S.eventually_germ hx hi)))
    exact ⟨b, mem_interior_iff_mem_nhds.mp hx, fun _ h ↦ (hs h).1,
      fun _ h ↦ (hs h).2.1, fun _ h ↦ (hs h).2.2⟩
  constructor
  · intro s hs V hV
    have approx (f : s) : ∃ U ∈ 𝓝 x, ApproxOn (poly K) (pt ⁻¹' U) f.val := by
      obtain ⟨D, ⟨U, hU, hD⟩, h⟩ := mem_line_germ.mp (hle (hs _ f.property))
      exact ⟨U, hU, h.mono hD⟩
    choose U hU ha using approx
    obtain ⟨b, hx, hs, hb, hi⟩ := pick _ (inter_mem hV (iInter_mem.mpr hU))
    obtain ⟨A, rfl, -, hg, hp⟩ := present b hb hi
    exact ⟨A, hx, fun _ h ↦ (hs h).1, hg, fun f hf ↦ hp f ((ha ⟨f, hf⟩).mono
      (preimage_mono fun _ h ↦ mem_iInter.mp (hs h).2 ⟨f, hf⟩))⟩
  · intro V hV
    obtain ⟨b, hx, hs, hb, hi⟩ := pick V hV
    exact ⟨b, hx, hs, expandable_of_reg b hb hi⟩

variable (K)

/-- The study on the line is admissible. More generally we get spots in any
study at points where `id` is regular and all germs are line germs. -/
public theorem lineFacts : LineFacts K where
  spot_of_le _ := spot_of_le
  admissible x hx := spot_of_le x hx (line_regOn_id x hx) le_rfl
  expandable b := expandable_of_reg b (subset_univ _) line_regOn_id

end OAI.NumberTheory.Langlands.Study
