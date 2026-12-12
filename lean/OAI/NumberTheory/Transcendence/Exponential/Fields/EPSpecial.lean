module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPConj
public import OAI.NumberTheory.Transcendence.Exponential.ME.CMSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CM
public import OAI.NumberTheory.Transcendence.Exponential.Fields.Gamma

/-!
# Special CM periods: elliptic and Gamma values
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.EP

open Complex NumberField IntermediateField Set
open scoped Real ComplexConjugate

variable {β t u v : ℂ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {D₀ : CMData E} {x : E →+* ℂ}

/-! ## Elliptic CM periods -/

open MixedTate.Elliptic

/-- Binomial exclusion in classes. -/
theorem elliptic_no_twist [CMFacts] [CMTheory] [CMNormalization]
    (h : ME.CMSeparation) (ht : EllipticPeriod t) (α : qbar) :
    mclass t + mclass (exp α) ≠ 0 := by
  obtain ⟨E, _, _, _, D', x, hd, ht⟩ := ht
  obtain ⟨y, hxy, hy⟩ : ∃ y, (x = y ∨ y = star x) ∧ D'.Hol y := by
    by_cases h : D'.Hol x
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, (CMFacts.hol_star _ _).mpr h⟩
  obtain ⟨p, hp, v, hv, hl⟩ := CMFacts.exists_period_vector D' hy hd
  obtain ⟨τ,hτ,h4,h6⟩ := CMNormalization.normalize ⟨D'.av,hd⟩ (CMFacts.not_nonCM D')
    v hv p hp.ne hl
  have ⟨h1,h2⟩ := h τ p hp.ne hτ h4 h6 α
  have hn (z : ℂ) (hz : z ≠ 0) (hs : ME.Separated (z * exp α)) :
      mclass z + mclass (exp α) ≠ 0 := by
    rw [← mclass_mul hz (exp_ne_zero _), Ne, mclass_eq_zero, ← isAlgebraic_iff_mem]
    exact hs.transcendental
  rcases hxy with rfl|rfl
  · rw [ht.mclass_eq hp]; exact hn p hp.ne h1
  rw [eq_sub_of_add_eq (ht.add_star hp), ← mclass_div tatePeriod_ne_zero hp.ne]
  exact hn _ (div_ne_zero tatePeriod_ne_zero hp.ne) h2

theorem ExpElliptic.assemblyStep [CMFacts] [CMTheory] [CMNormalization]
    [Grading] [ExpGrading] (h : ME.CMSeparation) : ExpElliptic := by
  intro β hβ hne t ht
  rw [ai_pair (Grading.free hβ) (exp_D _) (cm_le_D _ ht.mem.2),
    LinearIndependent.pair_iff' (exp_class_ne hβ hne)]
  intro r hr
  apply elliptic_no_twist h ht ⟨-(r • β), qbar.neg_mem (qbar.smul_mem hβ)⟩
  change _ + mclass (exp (-(r • β))) = _
  rw [← hr, mclass_exp, mclass_exp, map_neg, map_smul, add_neg_cancel]

/-- The two periods are multiplicatively independent by labels. -/
theorem li_periods [CMFacts] [CMTheory] (hu : D₀.Eigenperiod x u)
    (hv : D₀.Eigenperiod (star x) v) :
    LinearIndependent ℚ ![mclass u, mclass v] := by
  obtain ⟨L, hL, -⟩ := CMTheory.exists_label
  apply LinearIndependent.of_comp L
  have e : L ∘ ![mclass u, mclass v] =
      ![D₀.cmType.label x, D₀.cmType.label (star x)] := by
    funext i
    fin_cases i
    · exact (hL.eigenperiod hu).trans (D₀.label_eq _)
    · exact (hL.eigenperiod hv).trans (D₀.label_eq _)
  rw [e]
  exact CMType.linearIndependent_label_star _ _

private theorem triple_injective {a b : MClass} (h : LinearIndependent ℚ ![a,b]) :
    Function.Injective (fun z : {n : ℤ // n ≠ 0} × Fin 3 => z.1.val • ![a+b,a,b] z.2) := by
  let f (n : ℤ) : Fin 3 → ℤ × ℤ := ![(n,n),(n,0),(0,n)]
  have he (n : ℤ) (i : Fin 3) : n • ![a+b,a,b] i = (f n i).1 • a + (f n i).2 • b := by
    fin_cases i <;> simp [f]
  rintro ⟨⟨m,hm⟩,i⟩ ⟨⟨n,hn⟩,j⟩ (e : m • ![a+b,a,b] i = n • ![a+b,a,b] j)
  rw [he, he, ← sub_eq_zero, add_sub_add_comm, ← sub_smul, ← sub_smul] at e
  obtain ⟨e1,e2⟩ := LinearIndependent.pair_iff.mp (linearIndependent_rat_iff_int.mp h) _ _ e
  have : f m i = f n j := Prod.ext (sub_eq_zero.mp e1) (sub_eq_zero.mp e2)
  clear e e1 e2
  fin_cases i <;> fin_cases j <;> simp [f, hm, Ne.symm hn] at this ⊢ <;> exact this

private theorem siblings [Grading] (hu : u ∈ C) (hv : v ∈ C)
    (he : mclass u + mclass v = mclass π)
    (hi : LinearIndependent ℚ ![mclass u,mclass v]) (hβ : β ∈ qbar)
    (ha : ∀ j, AlgebraicIndependent qbar ![exp β, ![(π : ℂ), u, v] j]) :
    LinearIndependent qbar (powerFamily β u v) := by
  let z := ![(π : ℂ), u, v]
  have hz (j) : z j ∈ C := by fin_cases j; exact pi_mem; exact hu; exact hv
  have hd (j) : mclass (z j) ∈ D β := cm_le_D β (hz j).2
  have hl (j) : LinearIndependent ℚ ![mclass (z j), mclass (exp β)] :=
    li_pair_swap.mpr ((ai_pair (Grading.free hβ) (exp_D _) (hd j)).mp (ha j))
  refine (Grading.free hβ).li ?_ ?_ ?hne
  · rintro (j|⟨n,j⟩)
    · fin_cases j
      · change mclass 1 ∈ _; simp
      · exact exp_D _
    · change mclass (z j ^ n.val) ∈ _
      rw [mclass_zpow]
      exact zsmul_mem (hd j) _
  case hne =>
    rintro (j|⟨n,j⟩)
    · fin_cases j
      · exact one_ne_zero
      · exact exp_ne_zero _
    · exact zpow_ne_zero _ (hz j).1
  have e : mclass ∘ powerFamily β u v =
      Sum.elim ![0,mclass (exp β)] (fun w => w.1.val • mclass (z w.2)) := by
    funext i; rcases i with j|⟨n,j⟩
    · fin_cases j; exact mclass_one; rfl
    · exact mclass_zpow _ _
  rw [e, Sum.elim_injective]
  refine ⟨?_, ?_, ?_⟩
  · have hn : mclass (exp β) ≠ 0 := (hl 0).ne_zero 1
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hn, Ne.symm hn]
  · have e (j) : mclass (z j) = ![mclass u + mclass v,mclass u,mclass v] j := by
      rw [he]
      fin_cases j <;> rfl
    simp_rw [e]
    exact triple_injective hi
  · rintro i ⟨n,j⟩
    have hnj : mclass (z j) ≠ 0 := (hl j).ne_zero 0
    fin_cases i
    · rw [← Int.cast_smul_eq_zsmul ℚ]
      exact Ne.symm (smul_ne_zero (Int.cast_ne_zero.mpr n.prop) hnj)
    · exact Ne.symm (by
        rw [← Int.cast_smul_eq_zsmul ℚ]
        exact LinearIndependent.pair_iff' hnj |>.mp (hl j) _)

theorem Powers.assemblyStep [Grading] [CMTheory] [CMFacts] (he : ExpElliptic)
    (hp : ExpAndPi) : Powers where
  two_embeddings {E} _ _ _ d x y hd hxy := by
    classical
    have hx : x ≠ star x := by
      intro hx
      have h := CMFacts.hol_star d x
      rw [← hx] at h
      exact iff_not_self h
    have h : ({x, star x} : Finset _) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Embeddings.card, d.degree, hd]
      simp [hx]
    have hy : y ∈ ({x, star x} : Finset _) := by rw [h]; exact Finset.mem_univ _
    simpa [Ne.symm hxy] using hy
  periods d x u v hd hu hv := by
    have hu' : EllipticPeriod u := ⟨_, _, _, _, d, x, hd, hu⟩
    have hv' : EllipticPeriod v := ⟨_, _, _, _, d, _, hd, hv⟩
    have e := (hu.add_star hv).trans tate_class
    have hi := li_periods hu hv
    refine ⟨(mclass_mul hu.ne hv.ne).trans e, (ai_pair free_cm hu.mem_cmSpace
      hv.mem_cmSpace).mpr hi, ?_⟩
    intro β h hn
    apply siblings hu'.mem hv'.mem e hi h
    intro j; fin_cases j
    · exact hp β h hn
    · exact he β h hn u hu'
    · exact he β h hn v hv'

/-! ## Beta and Gamma label applications -/

/-- Special cases of the beta CM period construction. -/
def BetaElliptic : Prop :=
  EllipticPeriod (betaQ (1 / 3) (1 / 3)) ∧ EllipticPeriod (betaQ (1 / 4) (1 / 4))

theorem GammaEllipticExamples.assemblyStep (h : BetaElliptic) (he : ExpElliptic) :
    GammaEllipticExamples := by
  intro t ht
  suffices EllipticPeriod t from ⟨this, fun β hβ hn => he β hβ hn t this⟩
  rcases ht with rfl | (rfl : t = _)
  · rw [gamma_quarter_sq_div]; exact h.2
  · obtain ⟨c, hc, e⟩ := gamma_third_cube_div
    obtain ⟨_,_,_,_,_,_,hd,hp⟩ := h.1
    rw [e]
    exact ⟨_,_,_,_,_,_,hd,hp.of_mclass_eq (mul_ne_zero hc hp.ne) (mclass_mul_left hc c.prop _)⟩

theorem cyc_iff {g : GQ} {x y : ℚ} : Cyc g x y ↔ y = cycFrac g x := by
  constructor
  · rintro ⟨hy,z,hz,e⟩
    apply Eq.symm
    apply cycFrac_eq g hy
    rw [show cisQ x = z from Subtype.ext hz.symm]
    exact Subtype.ext e.symm
  · rintro rfl
    exact ⟨cycFrac_mem g x, cisQ x, rfl, congrArg Subtype.val (cisQ_cycFrac g x).symm⟩

theorem label_gamma (h : BetaPeriod) {L} (hL : IsLabel L) {z : ℚ} (hz : Int.fract z ≠ 0) :
    gammaClass z ∈ cmSpace ∧ L (gammaClass z) = gammaLabel z := by
  let W := (cmSpace.comap (LinearMap.fst _ _ _)) ⊓ (L.comp (LinearMap.fst _ _ _)).eqLocus (LinearMap.snd _ _ _)
  change (gammaClass z,gammaLabel z) ∈ W
  refine gamma_mem_of_beta W ⟨pi_mem.2, ?_⟩ ?_ hz
  · exact tate_class ▸ hL.tate
  intro a m ha hm
  have hm' : 0 < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨h1,h2⟩ := h (a / m) (1 / m) (by positivity) (by positivity) (by
    rw [← add_div, div_lt_one hm']
    exact_mod_cast hm)
  exact ⟨h1.mem_cmSpace, funext fun g => h2 L hL g _ _ (cyc_iff.mpr rfl) (cyc_iff.mpr rfl)⟩

theorem GammaLabels.assemblyStep [CMTheory] (h : BetaPeriod) : GammaLabels where
  cyc g x := ⟨_, cyc_iff.mpr rfl, fun _ => cyc_iff.mp⟩
  gamma x hx := by
    rw [rat_noninteger_iff] at hx
    obtain ⟨_,hL,-⟩ := CMTheory.exists_label
    obtain ⟨hm,he⟩ := label_gamma h hL hx
    refine ⟨⟨Gamma_rat_ne_zero hx, hm⟩, fun h0 => gammaLabel_ne_zero x ?_, ?_⟩
    · rw [← he, gammaClass, h0, map_zero]
    intro L hL g y hy
    rw [cyc_iff.mp hy, ← gammaClass, (label_gamma h hL hx).2]
    rfl

theorem GammaLabels.label (h : GammaLabels) {L} (hL : IsLabel L) {x : ℚ}
    (hx : ¬ ∃ n : ℤ, x = n) :
    L (mclass (Gamma x)) = gammaLabel x :=
  funext fun g => (h.gamma x hx).2.2 L hL g _ (cyc_iff.mpr rfl)

theorem int_relation {x y : ℂ} (hx : mclass x ≠ 0) (hy : mclass y ≠ 0)
    (h : mclass y ∈ Submodule.span ℚ {mclass x}) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ x ^ a * y ^ b ∈ qbar := by
  obtain ⟨n,hn,w⟩ := mem_span_rat_iff.mp h
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp w
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, ← Nat.cast_smul_eq_nsmul ℚ] at e
    exact smul_ne_zero (by positivity : (n : ℚ) ≠ 0) hy e.symm
  have hx' : x ≠ 0 := by rintro rfl; exact hx mclass_zero
  have hy' : y ≠ 0 := by rintro rfl; exact hy mclass_zero
  refine ⟨-a, n, neg_ne_zero.mpr ha, by positivity, ?_⟩
  rw [← mclass_eq_zero, mclass_mul (zpow_ne_zero _ hx') (zpow_ne_zero _ hy'), mclass_zpow,
    mclass_zpow, natCast_zsmul, neg_smul, e, neg_add_cancel]

theorem GammaApplications.assemblyStep [CMTheory] (h : GammaLabels) (ht : Trig)
    (he : ExceptionalLine) : GammaApplications where
  exceptional β hβ hn := by
    rintro x ⟨hx,hd⟩ y ⟨hy,hd'⟩
    have hx' := rat_noninteger_iff.mpr (rat_fract_ne_zero hx)
    have hy' := rat_noninteger_iff.mpr (rat_fract_ne_zero hy)
    obtain ⟨hx1,hx2,-⟩ := h.gamma x hx'
    obtain ⟨hy1,hy2,-⟩ := h.gamma y hy'
    have hcrit := (he β hβ hn).2
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((hcrit _ hx1 hx2).1.mp hd)
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp ((hcrit _ hy1 hy2).1.mp hd')
    have han : a ≠ 0 := by rintro rfl; exact hx2 (ha.symm.trans (zero_smul _ _))
    obtain ⟨L,hL,-⟩ := CMTheory.exists_label
    apply gammaLabel_not_proportional (r := b / a) hx hy
    rw [← h.label hL hx', ← h.label hL hy', ← map_smul, ← ha, smul_smul,
      div_mul_cancel₀ _ han, hb]
  relation β hβ hn x hx hd := by
    obtain ⟨hm,hne,-⟩ := h.gamma x hx
    obtain ⟨hc,hr⟩ := (he β hβ hn).2 _ hm hne
    exact ⟨hr hd, int_relation (he β hβ hn).1 hne (hc.mp hd)⟩
  trigGamma b hb hn x hx := ht b hb hn _ (h.gamma x hx).1 (h.gamma x hx).2.1

end OAI.NumberTheory.Transcendence.Exponential.EP
