module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Slots
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Pairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Support equality

Compare positivity of the tests on either side of the contact formula.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open MeasureTheory.Langlands Langlands

open Langlands.ArithmeticIntersections Arith _root_.MeasureTheory Filter Set Topology Multiplicative

private theorem pos {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : μ.support ∈ ae μ)
    {f : X → ℝ} (hf : Integrable f μ) (hc : Continuous f) (hn : 0 ≤ f) :
    (0 < ∫ x, f x ∂μ) ↔ ∃ x ∈ μ.support, 0 < f x := by
  constructor
  · intro h
    by_contra! k
    exact h.not_ge (integral_nonpos_of_ae (mem_of_superset hμ k))
  · rintro ⟨x,hx,h⟩
    exact (integral_pos_iff_support_of_nonneg hn hf).mpr <|
      (Measure.mem_support_iff_forall x).mp hx _ (hc.isOpen_support.mem_nhds h.ne')

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
variable {L : ℝ} {A B : Box L}

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [T2Space G] in
private theorem phase {U : Set G} (hu : MeasurableSet U) (u : IsClosed U) {z}
    (hz : z ∈ tsupport (A.bar hu)) : z.2 ∈ U := by
  refine closure_minimal ?_ (u.preimage continuous_snd) hz
  intro y hy
  by_contra h
  exact hy (A.bar_notMem hu (fun q => h q.2))

private theorem probe (z : TimeGroup G)
    (hb : B.band = A.band.shift z.1.toAdd) (ha : B.age = A.age)
    {W : Set G} (hW : W ∈ 𝓝 z.2) :
    ∃ f g : Profile G, f ≤ A.profile ∧ g ≤ B.profile ∧
      g = f.right z ∧ 0 < g.mass ∧ 0 < pairing f g z ∧
      ∀ a ∈ tsupport f, ∀ y, a * y ∈ tsupport g → y.2 ∈ W := by
  have c : Continuous (fun x : G × G => x.1⁻¹ * (x.2 * z.2)) := by fun_prop
  have h := c.tendsto (1,1) (U := W) (by simpa)
  rw [nhds_prod_eq] at h
  obtain ⟨s,hs,t,ht,st⟩ := mem_prod_iff.mp h
  obtain ⟨U,hU,u,sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hs ht)
  let V := (· * z.2⁻¹) ⁻¹' U
  have v : IsClosed V := u.preimage (by fun_prop)
  have hV : V ∈ 𝓝 z.2 := (continuous_id.mul_const z.2⁻¹).tendsto _ (by simpa)
  have pu : 0 < (haarProb G).real U := ENNReal.toReal_pos
    (((Measure.mem_support_iff_forall _).mp (by simp [Measure.support_eq_univ])) U hU).ne'
    (measure_ne_top _ _)
  have pv : 0 < (haarProb G).real V := ENNReal.toReal_pos
    (((Measure.mem_support_iff_forall _).mp (by simp [Measure.support_eq_univ])) V hV).ne'
    (measure_ne_top _ _)
  refine ⟨A.bar u.measurableSet, B.bar v.measurableSet, Box.bar_le_profile _,
    Box.bar_le_profile _, ?_, ?_, ?_, ?_⟩
  · ext y
    rw [Profile.right_apply, Box.bar_apply, Box.bar_apply]
    have hm : (y * z⁻¹).1.toAdd ∈ A.band.region ↔ y.1.toAdd ∈ B.band.region := by
      simp [hb, FBand.region, ← sub_eq_add_neg, lt_sub_iff_add_lt]
    classical
    exact if_congr (and_congr hm.symm Iff.rfl) ha rfl
  · rw [Box.mass_bar]
    exact mul_pos B.mass_pos pv
  · rw [pairing_bar _ _ _ hb (by simp [V])]
    exact mul_pos (Real.exp_pos _) (mul_pos (mul_pos A.moment_pos pu) B.pos)
  · intro a h1 y h2
    have k1 := phase _ u h1
    have k2 : a.2 * y.2 * z.2⁻¹ ∈ U := phase _ v h2
    have : a.2⁻¹ * (a.2 * y.2 * z.2⁻¹ * z.2) ∈ W :=
      @st (a.2, a.2 * y.2 * z.2⁻¹) ⟨(sub k1).1, (sub k2).2⟩
    simpa

variable {R : Arith} {P : PrimePlaces R} {t : Tape P L} {l : t.Label G}
variable {p : Nat.Primes} {Ω : Measure (TimeGroup G)} {w d : ℝ}
variable [SecondCountableTopology G]

omit [T2Space G] in
private theorem positive (ht : t.Valid) {x : ℝ}
    (he : Expected l p (Ω.restrict (stamp x)) A B w d)
    {f g} (hf : f ≤ A.profile) (hg : g ≤ B.profile) :
    (∃ e : P.Eval p, 0 < contact l e w d f g) ↔
    ∃ h ∈ onSupport (Ω.restrict (stamp x)) x, 0 < pairing f g (ofAdd x,h) := by
  have top : (P.law p).support = univ := Measure.support_eq_univ
  obtain ⟨i,i'⟩ := he.integrable hf hg
  have q := pos (by rw [top]; exact univ_mem) i (continuous_contact ..)
    (fun e => contact_nonneg e)
  simp only [top, mem_univ, true_and] at q
  rw [he.mean hf hg, mul_pos_iff_of_pos_left ht.mult_pos,
    pos Measure.support_mem_ae i' (continuous_pairing ..) (pairing_nonneg f g)] at q
  rw [← q]
  constructor
  · rintro ⟨⟨y,h⟩,m,hp⟩
    have cl : IsClosed (stamp (G := G) x) :=
      isClosed_eq continuous_fst.toAdd continuous_const
    have sub : (Ω.restrict (stamp x)).support ⊆ stamp x :=
      Measure.support_subset_of_isClosed cl (ae_restrict_mem cl.measurableSet)
    have hy : y.toAdd = x := sub m
    subst x
    exact ⟨h,m,hp⟩
  · rintro ⟨h,m,hp⟩
    exact ⟨(ofAdd x,h),m,hp⟩

theorem support_eq [LengthComplete R.G] [TangentAPI]
    (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses)
    {D : P.Eval p → Set (TimeGroup G)} {j : ℤ} (hj : 0 < j)
    (cov : ∀ e z, z ∈ D e → ∀ w, 0 ≤ w → ∀ f, e.tanGap (P.spec p) (t.T w)
      (l.kernel w f) (l.kernel w (f.right z)) = 0)
    (mixedInc : ∀ {A B C w d}, Range p j A B C w d →
      ∀ e : P.Eval p, Mixed l e (D e) j A B w d)
    (expected : ∀ {A B C w d}, Range p j A B C w d →
      Expected l p (Ω.restrict (stamp (j * logPrime p))) A B w d) :
    onSupport (Ω.restrict (stamp (j * logPrime p))) (j * logPrime p) =
      closure (⋃ e, slice (D e) p j) := by
  let x := j * logPrime p
  let A : Box L := ⟨⟨0, L, ht.pos, by simp⟩, 1, zero_lt_one⟩
  let B := A.shift x
  obtain ⟨C,w,d,r⟩ := Range.exists_common (p := p) (A := A) (B := B) hj rfl
  have cl : IsClosed (onSupport (Ω.restrict (stamp x)) x) :=
    Measure.isClosed_support.preimage (continuous_const.prodMk continuous_id)
  apply le_antisymm
  · intro h mh
    apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨f,g,hf,hg,-,-,pos',near⟩ := probe (ofAdd x,h) r.move rfl hW
    obtain ⟨e,hit⟩ := (positive ht (expected r) hf hg).mpr ⟨h,mh,pos'⟩
    have zero := contact_zero ht hl hp e r.width.le d
    have hm : 0 < mixed l e w d 0 f 0 g := by
      rw [mixed, zero, zero, contact_comm l e w d f 0, zero]
      simpa
    have q := ((mixedInc r e).increments (f := 0) (g := 0) bot_le hf bot_le hg).2 hm
    rw [tsub_zero, tsub_zero] at q
    obtain ⟨k,hk,a,ha,ha'⟩ := q
    exact ⟨k,near a ha _ ha', mem_iUnion.mpr ⟨e,hk⟩⟩
  · refine closure_minimal (iUnion_subset fun e h mh => ?_) cl
    apply cl.closure_subset
    apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨f,g,hf,hg,turn,mass,-,near⟩ := probe (ofAdd x,h) r.move rfl hW
    have hit : 0 < contact l e w d f g :=
      contact_pos ht hl hp e r hg mass (by rw [turn]; exact cov e _ mh _ r.width.le f)
    obtain ⟨k,hk,pos'⟩ := (positive ht (expected r) hf hg).mp ⟨e,hit⟩
    obtain ⟨a,ha,ha'⟩ := pairing_test _ _ _ pos'.ne'
    exact ⟨k,near a (subset_closure ha) (ofAdd x,k) (subset_closure ha'),hk⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
