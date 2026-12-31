module

public import OAI.NumberTheory.Langlands.Panel.EvalProof
import OAI.NumberTheory.Langlands.PrefixBand
import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.EvalBasic
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Prefix estimate

Move each input score to the common layout and grade all of them
by a single band filtration. This lands near the prescribed flat
points.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

section Cone

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
variable {ι V : Type*} [AddCommMonoid V]

private theorem sum_pair_le (f : V → X)
    (h : ∀ v w, coneAdd (f v) (f w) = f (v+w))
    (h0 : f 0 = 0)
    (s : Finset ι) (r : ι → V) (z : X) :
    ∑ i ∈ s, pairing (f (r i)) z ≤ pairing (f (∑ i ∈ s, r i)) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← h]
    exact (add_le_add (le_refl _) ih).trans (pairing_coneAdd_ge ..)

end Cone

open scoped Ac

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]

private theorem bounded_taper {U : D} {r : ℝ} (hr : 0 < r) {v : Score2 (Sb U)}
    (hb : v.InRange (-(1/r)) (1/r)) (hn : dist v 0 ≤ 100) : v.Taper r 100 := by
  have h : 1/r ≤ 100/r := by gcongr; norm_num
  exact ⟨hn, by rw [Score2.cap_eq_self (hb.mono (neg_le_neg h) h), dist_self]; positivity⟩


variable {Ω ι κ : Type} (P : Panel Ω C D) {X : C}
variable {η r δ A : ℝ} {L : Layout X ι} {z : Score2 (Sb (P.J X))}

/-- Move an arbitrary central pairing test onto the common layout.
The estimate applies with no thinness hypothesis on the test. -/
private def Lens (L : Layout X ι) (η : ℝ) (z : Score2 (Sb (P.J X)))
    (w : Score2 (Sb (P.J L.obj))) : Prop :=
  ∀ {A x x'}, 0 ≤ A →
    Score2.Taper x (η^2) (1000 * A) → Score2.Thin x' (1000 * A) →
    (P.J.relMap L.pack).Conveys x x' (1000 * (η^2)^4) →
    |pairing x' z - pairing x w| ≤ 10^11 * (η*A)

private theorem lens (hL : L.Fine (η^2)) (hη : 0 < η) (hz : dist z 0 ≤ 1) :
    ∃ w, dist w 0 ≤ 10 ∧ P.Lens L η z w := by
  let R := P.J.relMap L.pack
  let z' := z.cap (1/η^2)
  let w := R.flip.pushScore (1/η^2) z'
  have hk : 0 ≤ 1/η^2 := by positivity
  have hfee : R.flip.defect (len D) ≤ (η^2)^4 :=
    (R.defect_flip _).le.trans ((P.scales_J.defect_eq _).le.trans hL.defect)
  have hc : R.flip.Conveys z' w ((η^2)^4) :=
    (R.flip.conveys_pushScore (z.range_cap hk)).mono hfee
  have hn := (z.cap_dist_zero hk).trans hz
  have bw := R.flip.inRange_pushScore z' hk
  have hw : dist w 0 ≤ 10 := by
    apply (hc.dist_add_fee (R.flip.conveys_zero.mono hfee) hk bw (Score2.zero_inRange hk)).trans
    rw [show (η^2)^4 = (η^4)^2 by ring, Real.sqrt_sq (by positivity),
      show 4 * (1/η^2) * η^4 = 4*η^2 by field_simp]
    linarith [hL.one]
  refine ⟨w, hw, ?_⟩
  intro A x y hA hx hy h
  have h' : R.Conveys w z' (1000 * (η^2)^4) := by
    simpa using hc.flip.mono (show _ ≤ 1000 * (η^2)^4 by
      linarith [show 0 ≤ (η^2)^4 by positivity])
  have h₁ := h.error_pair h' (P.pack_fee_le hL) hL.pos hL.one hx (hy.taper hL.pos)
    (bounded_taper hL.pos bw (hw.trans (by norm_num)))
    (bounded_taper hL.pos (z.range_cap hk) (hn.trans (by norm_num)))
  rw [abs_sub_comm] at h₁
  apply (abs_sub_le _ (pairing y z') _).trans
  apply (add_le_add (hy.cut_pair hη hz) h₁).trans
  have he : η^2 ≤ η := by nlinarith [hL.one]
  linarith [mul_le_mul_of_nonneg_right he hA, mul_nonneg hη.le hA]

variable [BookAPI] [SplitAPI] [Finite Ω] [Nonempty Ω] [Finite ι] [Finite κ]
variable {σ : ι → Type} [∀ i, Fintype (σ i)]
variable (L) (p : ∀ i, Page Ω (σ i))

private def plate (u : ∀ i, σ i → ℝ) := P.mix L.split (stairPoints p u)

omit [SplitAPI] [Finite Ω] [Nonempty Ω] in
private theorem plate_add (u v) : coneAdd (P.plate L p u) (P.plate L p v) = P.plate L p (u+v) :=
  P.mixLaw_add _ fun _ => (Book.map_point_add ..).symm

omit [SplitAPI] [Finite Ω] [Nonempty Ω] in
private theorem plate_smul (a : ℝ) (ha : 0 ≤ a) (u) :
    dilate a (P.plate L p u) = P.plate L p (a • u) :=
  P.mixLaw_dilate _ fun _ => (Book.map_point_smul _ _ _ ha).symm

variable {L}

omit [SplitAPI] in
private theorem plate_dist (hL : L.Fine r) {u v}
    (hv : P.Calm (stairPoints p (v-u)) A) :
    dist (P.plate L p v) (P.plate L p u) ≤ 5*A := by
  have hd := dist_coneAdd_le (P.plate L p (v-u)) (P.plate L p u) 0 (P.plate L p u)
  rw [P.plate_add, sub_add_cancel, coneAdd_zero_left, dist_self, add_zero] at hd
  rw [mul_comm]
  exact hd.trans ((P.mixLaw_norm _ hv).trans (mul_le_mul_of_nonneg_left (fine_mass hL) hv.1))

variable {P p} {ε : ℝ} {u : ∀ i, σ i → ℝ} (b : P.StairBands p u ε)

/-- Move a score to the common layout. The graded gap transfers. -/
private theorem cross (hL : L.Fine r) {N : Layout X ι} (hN : N.Fine r)
    (h : N.Aligns (len C) L (r^4))
    {x x'} (hc : (P.J.relMap N.pack).Conveys x x' (17 * N.defect (len C)))
    (hx : x.Thin (5*A)) {v} (hv : P.Calm v A) :
    ∃ a : Score2 (Sb (P.J L.obj)), a.Taper r (1000*A) ∧
      (P.J.relMap L.pack).Conveys a x' (1000 * r^4) ∧
      dist ((b.bands L.split).facet a) (P.mix L.split v) ≤
        dist ((b.bands N.split).facet x) (P.mix N.split v) + 2000000 * r * A := by
  obtain ⟨R,hr,hd,-,he⟩ := h
  let T := P.J.relMap R
  have htd : T.defect (len D) ≤ r^4 := (P.scales_J.defect_eq _).le.trans hd
  have htd' := htd.trans (pow_le_one₀ hL.pos.le hL.one)
  have ha := ((T.thin_carry htd' hx).mono (show _ ≤ 1000*A by linarith [hv.1])).taper hL.pos
  have hh := T.conveys_carry hx
  have h₀ : 0 ≤ r^4 := by positivity
  refine ⟨_, ha, ?_, ?_⟩
  · have h' := hh.flip.seq hc
    unfold T at h'
    rw [← AF.relMap_flip, ← P.exactJ.relMap_seq] at h'
    apply (h'.change _).mono
    rw [P.scales_J.dist₁_eq, RelA.dist₁_comm]
    linarith [hN.defect]
  · have hg := hh.grade (b.bands N.split).grading (b.bands L.split).grading
    rw [(b.maps hr).grade] at hg
    have hdif := (hg.mono (by linarith)).error_dist ((P.conveys_mix hr v).mono (by linarith))
      (by linarith) hL.pos
      (grade_taper _ ((hx.mono (show _ ≤ 1000*A by linarith [hv.1])).taper hL.pos))
      (grade_taper _ ha) (P.taper_mix hN hv) (P.taper_mix hL hv)
    linarith only [(abs_le.mp hdif).1]

private theorem prefix_one (hL : L.Fine (η^2)) {M : Layout X κ} (hM : M.Fine (η^2))
    {f : κ → ι} (href : M.Refines (len C) L f (η^8))
    (hη : 0 < η) (hδ : 0 ≤ δ)
    {w} (hw : P.Lens L η z w) (hn : dist w 0 ≤ 10)
    {v} {x} (hx : P.Calm x A) (hv : P.Calm (stairPoints p v) A)
    (hadd : ∀ i (Y : C), dist
      (coneAdd (P.book Y (x i)) (P.book Y (stairPoints p u (f i))))
      (P.book Y (stairPoints p (v+u) (f i))) ≤ δ * Real.sqrt (len C Y)) :
    pairing (P.eval M x) z ≤ pairing (P.plate L p v) ((b.bands L.split).facet w)
      + evalConst * (δ+η*A) + 20*ε := by
  let N := M.map f
  let S := b.bands N.split
  let a := S.facetAxis b.c
  let m : Score2 (Sb (P.J N.obj)) := P.mix M.split x
  have hu : dist (P.plate N p u) a ≤ ε := b.approx N.split (fine_mass (hM.map f))
  have hlocal : dist (S.facet m) (P.plate N p v) ≤ ε + δ * 5 + ε := by
    refine (S.facet_land b.anti _ (b.stable N.split v)).trans ?_
    change dist (coneAdd m a) (coneAdd (P.plate N p v) a) ≤ _
    refine (dist_triangle4 _ (coneAdd m (P.plate N p u))
      (coneAdd (P.plate N p v) (P.plate N p u)) _).trans ?_
    gcongr
    · rw [dist_comm]
      exact (dist_coneAdd_le ..).trans (by simpa using hu)
    · rw [P.plate_add]
      unfold plate
      change dist (coneAdd (P.mix M.split x) (P.mix (M.split.map f) _)) (P.mix (M.split.map f) _) ≤ _
      rw [mixLaw_map, mixLaw_map]
      exact (P.mixLaw_add_bound _ hδ (fun i => hadd i _)).trans
        (mul_le_mul_of_nonneg_left (fine_mass hM) hδ)
    · exact (dist_coneAdd_le ..).trans (by simpa using hu)
  rw [show η^8 = (η^2)^4 by ring] at href
  obtain ⟨y,hy,hc,hd⟩ := cross b hL (hM.map f) href
    (P.models_eval M x) (P.thin_layout_mix hM hx) hv
  let T := b.bands L.split
  have hp := (le_abs_self _).trans ((abs_pairing_sub_le
    (T.facet y) (P.plate L p v) (T.facet w)).trans
    (mul_le_mul_of_nonneg_left ((T.facet_radius _).le.trans hn) dist_nonneg))
  have hw' := (le_abs_self _).trans (hw hx.1 hy (P.thin_eval hM hx) hc)
  have he : η^2 ≤ η := by nlinarith [hL.one]
  change dist (T.facet y) (P.plate L p v) ≤ dist (S.facet m) (P.plate N p v) + _ at hd
  unfold evalConst
  linarith only [T.facet_pair y w, hp, hw', hd, hlocal, hδ,
    mul_le_mul_of_nonneg_right he hx.1, mul_nonneg hη.le hx.1]

private theorem prefix_target (hL : L.Fine (η^2))
    (hη : 0 < η) {β : ℝ} (hβ : 0 ≤ β)
    {w} (hw : P.Lens L η z w) (hn : dist w 0 ≤ 10)
    {y} (hy : P.Calm (stairPoints p y) A) (hu : P.Calm (stairPoints p (y - β • u)) δ) :
    pairing (P.plate L p y) ((b.bands L.split).facet w) ≤ pairing (P.eval L (stairPoints p y)) z
      + evalConst * (δ+η*A) + 20*β*ε := by
  let S := b.bands L.split
  let a := dilate β (S.facetAxis b.c)
  have hd : dist (P.plate L p y) a ≤ 5*δ + β*ε := by
    apply (dist_triangle ..).trans (add_le_add (P.plate_dist p hL hu) _)
    rw [← P.plate_smul _ _ _ hβ, dist_dilate _ _ hβ]
    exact mul_le_mul_of_nonneg_left (b.approx L.split (fine_mass hL)) hβ
  have he : pairing a (S.facet w) = pairing a w := by
    rw [pairing_dilate _ _ hβ, pairing_dilate _ _ hβ, S.facet_pair_axis b.anti]
  have hp x (hx : dist x 0 ≤ 10) := abs_le.mp ((abs_pairing_sub_le _ _ x).trans
    (mul_le_mul hd hx dist_nonneg (dist_nonneg.trans hd)))
  have hw' := (abs_le.mp (hw hy.1 (P.taper_mix hL hy)
    (P.thin_eval hL hy) (P.conveys_eval hL _))).1
  unfold evalConst plate
  unfold plate at hp
  linarith only [he, hw', (hp (S.facet w) ((S.facet_radius _).le.trans hn)).2,
    (hp w hn).1, hu.1, mul_nonneg hη.le hy.1]

omit [BookAPI] [SplitAPI] in
private theorem close_eps {a b : ℝ} (c : ℝ) (h : ∀ ε > 0, a ≤ b + c*ε) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases le_or_gt c 0 with hc | hc
  · linarith [h 1 one_pos]
  simpa [mul_div_cancel₀ _ hc.ne'] using h _ (div_pos hε hc)

omit [BookAPI] [SplitAPI] in
private theorem unit_test {Y : Type*} [MetricSpace Y] [Zero Y] [CAT0Cone Y]
    {J : Type} [Fintype J] {x : J → Y} {y : Y} {c : ℝ}
    (h : ∀ z : Y, dist z 0 ≤ 1 → ∑ j, pairing (x j) z ≤ pairing y z + c)
    (z : Y) : ∑ j, pairing (x j) z ≤ pairing y z + c * dist z 0 := by
  rcases (dist_nonneg (x := z) (y := 0)).eq_or_lt with he|he
  · simp [dist_eq_zero.mp he.symm]
  specialize h (dilate (dist z 0)⁻¹ z)
    (by rw [dist_dilate_zero _ (by positivity), inv_mul_cancel₀ he.ne'])
  simp_rw [pairing_dilate_right _ _ (inv_nonneg.mpr he.le)] at h
  rw [← Finset.mul_sum, inv_mul_le_iff₀ he, mul_add, ← mul_assoc,
    mul_inv_cancel₀ he.ne', one_mul] at h
  rwa [mul_comm c]

public theorem prefixAPI_of_panel : PrefixAPI where
  support := by
    intro Ω _ _ C D _ _ _ _ _ _ X P η A δ J I _ _ κ _ σ _ L M f p y r u x β
      hη hδ hβ hL hM href hy hr hx hsum hu hadd
    apply unit_test
    intro z hz
    obtain ⟨w,hn,hw⟩ := P.lens hL hη hz
    let := Fintype.ofFinite I
    apply close_eps (20*β + 20*Fintype.card J)
    intro ε hε
    obtain ⟨b⟩ := P.stairBands p u hε
    have ht := prefix_target b hL hη hβ hw hn hy ⟨hδ,hu⟩
    have hi (i) := prefix_one b hL (hM i) (href i) hη hδ hw hn (hx i) (hr i) (hadd i)
    have hs : ∑ i, r i = y := funext fun j => by rw [Finset.sum_apply]; exact hsum j
    have h0 : P.plate L p 0 = 0 := by simpa using (P.plate_smul L p 0 le_rfl y).symm
    apply (Finset.sum_le_sum (fun i _ => hi i)).trans
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply (add_le_add (add_le_add (sum_pair_le _ (P.plate_add L p) h0 ..) le_rfl) le_rfl).trans
    rw [hs]
    unfold stairPoints at ht
    linarith only [ht]

end OAI.NumberTheory.Langlands.Panel
