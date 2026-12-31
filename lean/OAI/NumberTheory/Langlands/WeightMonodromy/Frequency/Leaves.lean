module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Partial
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.PNT.Down
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Continuation
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.PNT.Higher

/-!
Using continuation on partial Euler data. Also the reduction
of the trace sum estimate to that over ℚ, gathering degree-one terms over p.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open FRep PNT

section
variable
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))
  (ι : QpBar p ≃+* ℂ) (w : ℤ) (S : Finset (FinPlace F))

private def scale (v : FinPlace F) (x : QpBar p) : ℂ :=
  ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι x

open Classical in
private def datum : EulerData F where
  roots v := if v ∈ S then 0 else (X.aFrobRoots v).map (scale ι w v)
  arch _ := 0
  conductor := 1
  conductor_pos := zero_lt_one

set_option backward.isDefEq.respectTransparency.types false in
private lemma coeff : primeCoeff (datum X ι w S) = partialTrace X ι w S := by
  funext v
  simp only [partialTrace, primeCoeff, datum]
  split
  · simp
  rw [aFrobTrace, ← X.sum_roots, map_multiset_sum]
  simp [scale, aFrobRoots, ← Multiset.sum_map_mul_left, Complex.real_smul]

private lemma factor (z : ℂ) (v : FinPlace F) :
    partialFactor X ι S (z + w/2) v = (datum X ι w S).localFinite v z := by
  rw [EulerData.localFinite_apply, partialFactor]
  simp only [datum]
  split
  · simp
  rw [Multiset.map_map]
  congr 3
  funext x
  simp only [Function.comp_apply, scale, Complex.real_smul]
  have hv : 0 < (v.q : ℝ) := (ideals F).pos v
  rw [Complex.ofReal_cpow hv.le]
  push_cast
  rw [show -(z + w/2) = -(w : ℂ)/2 + -z by ring, Complex.cpow_add _ _ (by exact_mod_cast hv.ne')]
  ring

variable {X w S} [PeriodRings] [GeoAPI] [LocalWDData] [AwayTheorem]

public lemma radius (h : ForPartial X w S) {v : FinPlace F} (hv : v ∉ S) :
    ∀ x ∈ X.aFrobRoots v, HasAllNorm x ((v.q : ℝ)^((w : ℝ)/2)) := by
  refine Semisimple.induction
    (P := fun Y => Y.IsSubquotient X →
      ∀ x ∈ Y.roots v.aFrob, HasAllNorm x ((v.q : ℝ)^((w : ℝ)/2)))
    h.semisimple ?_ ?_ ?_ (.refl _)
  · intro A B i ih e
    rw [← i.roots]
    exact ih (i.isSubquotient.trans e)
  · simp [roots_zero]
  · intro A B ha _ ih e
    have ses := ses_prod A B
    have sub := ses.isSubquotient_left.trans e
    have hp := (AwayTheorem.away (h.geom.of_subquotient sub) ha).weight v
      ((h.good v hv).of_subquotient sub)
    rw [h.weights A ha sub] at hp
    push_cast at hp
    rw [roots_prod]
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (hp x) (ih (ses.isSubquotient_right.trans e) x)

omit [PeriodRings] [GeoAPI] [LocalWDData] [AwayTheorem] in
private lemma card (v : FinPlace F) :
    ((datum X ι w S).roots v).card ≤ X.dim := by
  simp only [datum]
  split <;> simp [aFrobRoots, card_roots]

private lemma bound (h : ForPartial X w S) (v : FinPlace F) :
    ∀ x ∈ (datum X ι w S).roots v, ‖x‖ ≤ 1 := by
  simp only [datum]
  split
  · simp
  rename_i hv
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  have hh := ((radius h hv y hy).map ι).norm
  rw [scale, norm_smul, Real.norm_of_nonneg (by positivity), hh,
    ← Real.rpow_add (show 0 < (v.q : ℝ) from (ideals F).pos v), neg_div, neg_add_cancel, Real.rpow_zero]

public lemma trace_bound (h : ForPartial X w S) (v : FinPlace F) :
    ‖partialTrace X ι w S v‖ ≤ X.dim := by
  rw [← coeff, primeCoeff]
  refine le_trans (norm_multiset_sum_le _) ?_
  refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact bound ι h v y hy
  · simpa using card (X := X) (w := w) (S := S) ι v

variable {ι}

set_option backward.isDefEq.respectTransparency.types false in
public theorem half_plane (h : ForPartial X w S)
    (hl : Law (ideals F) (partialTrace X ι w S) (X.tateMult w)) :
    HalfPlane X ι w S := by
  rw [← coeff] at hl
  have ht : (datum X ι w S).Tempered := by
    refine ⟨⟨⟨X.dim, card ι⟩, fun v x hx => ?_⟩, ?_⟩
    · simpa using bound ι h v x hx
    simp [EulerData.shifts, datum]
  unfold HalfPlane
  simp_rw [factor]
  exact continuation ht hl

end

variable {F : Type} [Field F] [NumberField F]

@[expose] public def first (f : FinPlace F → ℂ) (w : FinPlace F) : ℂ :=
  if w.q = w.p.val then f w else 0

@[expose] public def gathered (f : FinPlace F → ℂ) (v : FinPlace ℚ) : ℂ :=
  ∑ w ∈ v.over (algebraMap ℚ F), first f w

variable {f : FinPlace F → ℂ} {m : ℂ}

private lemma gather (t X : ℝ) :
    (ideals ℚ).theta (twist (ideals ℚ) (gathered f) t) X =
      (ideals F).theta (twist (ideals F) (first f) t) X := by
  let a := twist (ideals ℚ) (gathered f) t
  let b := twist (ideals F) (first f) t
  have eq (v) : a v = ∑ w ∈ v.over (algebraMap ℚ F), b w := by
    unfold a b twist gathered
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases hd : w.q = w.p.val
    · rw [Size.L, Size.L, ideals_q, ideals_q, q_eq ((w.mem_over ..).mp hw) hd]
    simp [first, hd]
  have e (j : ℂ →L[ℝ] ℝ) :
      j ((ideals ℚ).theta a X) = j ((ideals F).theta b X) := by
    have ed : PNT.down ℚ (fun w => j (b w)) = fun v => j (a v) := by
      ext; simp [eq, down]
    have hb : ∀ w, j (b w) ≠ 0 → w.q = w.p.val := by
      intro w hw
      by_contra hd
      exact hw (by simp [b, twist, first, hd])
    have h := theta_down ℚ _ hb X
    rw [ed] at h
    simpa only [Size.theta,map_sum,map_smul] using h
  exact Complex.ext (e Complex.reCLM) (e Complex.imCLM)

public lemma law_of_gathered (hl : Law (ideals ℚ) (gathered f) m)
    {D : ℝ} (hd : 0 ≤ D) (h : ∀ w, ‖f w‖ ≤ D) :
    Law (ideals F) f m := by
  have a : Law (ideals F) (first f) m := by
    obtain ⟨C,n,hc,hl⟩ := hl
    simp_rw [gather] at hl
    exact ⟨C,n,hc,hl⟩
  have b : Law (ideals F) (f - first f) 0 := by
    refine ⟨D * Module.finrank ℚ F,1,by positivity,fun t X hx => ?_⟩
    rw [zero_mul, sub_zero]
    refine (theta_higher hd hx (fun w hw => ?_) (fun w hw => ?_)).trans ?_
    · simp [twist, first, hw]
    · rw [twist, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im]
      simpa [first, hw] using h w
    rw [envelope, pow_one]
    simp only [mul_assoc]
    gcongr
    have ht := Real.log_nonneg (show 1 ≤ 2 + |t| by linarith [abs_nonneg t])
    nlinarith [Real.log_nonneg hx]
  simpa using b.add a

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
