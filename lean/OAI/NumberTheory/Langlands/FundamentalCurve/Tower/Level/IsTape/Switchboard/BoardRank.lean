module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FactorLaw

import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TightEval
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

/-!
# Sharp bound for switching board

Roof-sector rank calculation: after residue, the kernels can be bounded by
an intersection of conditions in one compact arc. In each window we only
need the single factor for the active sector.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Switchboard

open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Slot
open scoped Ac

private lemma budget {C : Ac.{0}} [Tensor C] {S : WireSys C} {E Z : C}
    {p : WinRead S} {d} (h : p.Good d) {s} (hs : 0 ≤ s)
    {β : Mor E Z} {K : p.pred Z} (hk : Split p.toRawPP β K)
    (α : Mor E Z) (cov : p.mark s Z ≤ K ⊔ p.map α ⊤) :
    rk (p.pre α K) ≤ s * S.mass E := by
  let R := link p.toRawPP α β K
  have hr : IsArrow _ R := arrow_link _ _ hk.fills hk.ker
  have e : rk (p.pre α K) + rk (p.ran R) = rk (⊤ : p.pred E) := by
    rw [← ker_link _ _ β]
    exact (p.len.ker_add_ran R).trans (arrow_len hr)
  have l : p.mark s E ≤ p.ran R := by
    rw [ran_link, ← p.map_le_iff]
    exact ((p.mark s).stable β).trans cov
  have l' := rk_mono l
  rw [h.rk_top] at e
  rw [h.rk_mark,max_eq_left hs] at l'
  linarith only [e,(mul_le_mul_of_nonneg_right (le_max_left _ _) (S.mass_nonneg E)).trans l']

attribute [local implicit_reducible] NNReal.toReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l}
    {E X Y : B.R.N} {w u : NNReal}
    {q p : Nat.Primes} {χ : L.CompactPt} {δ : ℝ}
    {f g H : Profile L.K}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactArc]

variable (b : Switchboard hl χ H δ)
    (W : (hl.arc χ.label).Walk (L.compactLaw χ.label)
      g.tightWidth 0 (g.fiber χ) (fun x => x.read (g.fiber χ x)))

omit [WindowCore] in
private lemma integrate (x : L.unary.pred (hl.tight g ⊗ₒ b.E))
    {s : L.CompactPt → ℝ} (hi : Integrable s (L.compactLaw χ.label))
    (h : ∀ i : Fin b.n, ∃ u v, W.rel u v ∧
      x ≤ L.unary.map (tBraid _ _).hom u ∧
      ∀ᵐ z ∂L.compactLaw χ.label, b.cell z = i → rk (v z) ≤ s z) :
    rk x ≤ t.mult * ∫ z, s z ∂L.compactLaw χ.label := by
  have H := hl.arcLaws χ.label
  have S := H.shows (χ.endDate (f := g) (w := g.tightWidth) le_rfl)
  have aux (I : Finset (Fin b.n)) : ∃ u v, W.rel u v ∧
      x ≤ L.unary.map (tBraid _ _).hom u ∧
      ∀ᵐ z ∂L.compactLaw χ.label, b.cell z ∈ I → rk (v z) ≤ s z := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨_,_,W.top b.E, by rw [S.den_zero, L.unary.map_hom_top]; exact le_top, by simp⟩
    | @insert i I _ ih =>
      obtain ⟨u,v,r,l,k⟩ := h i
      obtain ⟨u',v',r',l',k'⟩ := ih
      refine ⟨_,_,W.inf r r', ?_, ?_⟩
      · rw [L.unary.map_hom_inf]
        exact le_inf l l'
      · filter_upwards [k,k'] with z hz hz' he
        rcases Finset.mem_insert.mp he with he|he
        · exact (rk_mono inf_le_left).trans (hz he)
        · exact (rk_mono inf_le_right).trans (hz' he)
  obtain ⟨u,v,r,l,k⟩ := aux Finset.univ
  apply (rk_mono l).trans
  rw [L.unary.rk_map_hom, W.rank r, S.den_bot (χ.integral_fiber _),
    L.unary.rk_bot, add_zero, ← H.mult]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae (W.integrable r) hi (k.mono fun _ h => h (Finset.mem_univ _)))
    S.mult_pos.le

omit [WindowCore] in
private lemma played (i : Fin b.n) :
    ∃ u v, W.rel u v ∧
      L.unary.map (tBraid _ _).hom u = χ.residue (b.den g i) ∧
      ∀ z, b.cell z = i → v z = ⊥ := by
  have e : Arc.Earlier ((b.part i g).fiber χ) (g.fiber χ) :=
    ⟨fun _ => Profile.fiber_nonneg ..,Profile.fiber_measurable ..,
      Profile.fiber_mono χ (b.toFan.le i g)⟩
  refine ⟨_,_,W.mark b.E e.nonneg e, ?_, ?_⟩
  · have m : (b.part i g).mass ≤ g.tightWidth := Profile.mass_le_mass (b.toFan.le i g)
    rw [den, (L.compactCalendar.tangent χ).cyl, (hl.arcLaws χ.label).kernel m rfl]
    exact L.unary.ten.braid_lcyl ..
  · rintro z rfl
    rw [b.fiber,Pi.zero_apply,sub_zero]
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [((L.compactCalendar.tangent z).good _).rk_mark]
    simp

variable (g)

public lemma graph :
    IsArrow L.unary.toRawPP (χ.residue (b.op g)) := by
  apply arrow_of_large
  · rw [(L.compactCalendar.tangent χ).rank]
    exact b.large g
  symm
  apply eq_of_le_of_rk_ge bot_le
  obtain ⟨W⟩ := ((hl.arcLaws χ.label).shows
    (χ.endDate (f := g) (w := g.tightWidth) le_rfl)).walk_zero
  refine (b.integrate W _ (integrable_const (0 : ℝ)) ?_).trans (by simp)
  intro i
  obtain ⟨u,v,r,l,k⟩ := b.played W i
  exact ⟨u,v,r,(b.mul_le g i).trans l.ge,Eventually.of_forall fun z h => by simp [k z h]⟩

public lemma sharp (hd : 0 ≤ δ) :
    rk (L.unary.ker (χ.residue (b.op g))) ≤
      t.mult * ((H.mass + 3*δ) * L.unary.mass b.E) := by
  have S := (hl.arcLaws χ.label).shows (χ.endDate (f := g) (w := g.tightWidth) le_rfl)
  obtain ⟨W⟩ := S.walk_zero
  have hi := (χ.endDate (f := b.Q) (w := b.Q.tightWidth) le_rfl).integrable
  refine (b.integrate W _
    ((hi.add (integrable_const (3*δ))).mul_const (L.unary.mass b.E)) ?_).trans ?_
  · intro i
    obtain ⟨u,v,r,l,k⟩ := b.played W i
    have R := W.pre (b.sw i).α (W.sup (W.cut (b.sw i).K) (W.map (b.sw i).β r))
    rw [S.gCut_zero, S.den_zero, inf_top_eq, S.den_bot (χ.integral_fiber _), sup_bot_eq] at R
    refine ⟨_,_,R,?_,?_⟩
    · apply (b.ker_le g i).trans
      rw [Switch.rb, L.unary.map_hom_pre _ _ (tBraid_nat ..),
        L.unary.map_sup, L.unary.map_hom_map _ _ (tBraid_nat ..), l]
    · filter_upwards [L.ae_compactLaw χ.label] with z hz e
      simp only [Pi.add_apply]
      rw [k z e, PP.map_bot, sup_bot_eq]
      have g' := (L.compactCalendar.tangent z).good (g.fiber χ z)
      have sp := (b.sw i).split'
      have up := (b.sw i).upper
      rw [← hz] at sp up
      have c := b.cost z
      rw [e] at c
      exact budget g' (add_nonneg (Profile.fiber_nonneg ..) (by positivity))
        (sp _ _) _ ((g'.anti c _).trans (up ..))
  · simp only [Pi.add_apply]
    rw [integral_mul_const, integral_add hi (integrable_const _),
      χ.integral_fiber,b.Q_mass]
    simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.Switchboard
