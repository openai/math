module

public import OAI.NumberTheory.Langlands.WeightMonodromy.CompareAPI
public import OAI.NumberTheory.Langlands.FRep.Recognized
import OAI.NumberTheory.Langlands.RootBound

/-!
# Packaging matches on a filter
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open _root_.Filter

noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

variable {l : Filter (FinPlace F)} {x u : AbsGal F → QpBar p} {y z : AbsGal F → QpBar p'}

/-- A match of integral values on a filter, specifying field and exponent. -/
structure Match (ι : AlgClosure ℚ →+* QpBar p) (ι' : AlgClosure ℚ →+* QpBar p')
    (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ) (l : Filter (FinPlace F))
    (x : AbsGal F → QpBar p) (y : AbsGal F → QpBar p') : Prop where
  finite : FiniteDimensional ℚ E
  nonneg : 0 ≤ β
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in l, ∃ t ∈ E,
    x v.aFrob = ι t ∧ y v.aFrob = ι' t ∧ IsIntegral ℤ t ∧ AllNormLe t (C * (v.q : ℝ) ^ β)

namespace Match

theorem matches_chorus {I I' : Type} [Fintype I] [Fintype I']
    {c : Chorus (QpBar p) (AbsGal F) I} {d : Chorus (QpBar p') (AbsGal F) I'}
    (h : Match ι ι' E β l c.char d.char) : c.Matches ι d ι' l :=
  let ⟨C, hC, hb⟩ := h.bound
  ⟨E, h.finite, β, C, h.nonneg, hC, hb⟩

theorem self (h : Match ι ι' E β l x y) {j : AlgClosure ℚ →+* QpBar p}
    (hj : ∀ t ∈ E, j t = ι t) : Match ι j E β l x x := by
  obtain ⟨C, hC, hbound⟩ := h.bound
  refine ⟨h.finite, h.nonneg, C, hC, ?_⟩
  filter_upwards [hbound] with v hv
  obtain ⟨t, ht, hx, -, h⟩ := hv
  exact ⟨t, ht, hx, hx.trans (hj _ ht).symm, h⟩

theorem add (h : Match ι ι' E β l x y) (h' : Match ι ι' E β l u z) :
    Match ι ι' E β l (x + u) (y + z) := by
  obtain ⟨C, hC, hxy⟩ := h.bound
  obtain ⟨D, hD, huz⟩ := h'.bound
  refine ⟨h.finite, h.nonneg, C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hxy, huz] with v hx hy
  obtain ⟨s, hs, hx, hy', hsi, hsb⟩ := hx
  obtain ⟨t, ht, hu, hz, hti, htb⟩ := hy
  rw [Pi.add_apply, Pi.add_apply, hx, hy', hu, hz, add_mul]
  exact ⟨_, E.add_mem hs ht, (map_add _ _ _).symm, (map_add _ _ _).symm,
    hsi.add hti, hsb.add htb⟩

theorem int (h : Match ι ι' E β l x y) (n : ℤ) :
    Match ι ι' E β l (fun g => n * x g) (fun g => n * y g) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  have hn : AllNormLe (n : AlgClosure ℚ) |(n : ℝ)| :=
    by
      have hn' : AllNormLe (n : ℚ) |(n : ℝ)| :=
        allNormLe_iff.mpr fun _ => by simp
      simpa using hn'.map (algebraMap ℚ (AlgClosure ℚ))
  refine ⟨h.finite, h.nonneg, |(n : ℝ)| * C, by positivity, ?_⟩
  filter_upwards [hb] with v hv
  obtain ⟨t, ht, hx, hy, hti, htb⟩ := hv
  rw [hx, hy, mul_assoc]
  exact ⟨_, E.mul_mem (intCast_mem _ n) ht, by simp, by simp,
    (isIntegral_intCast _).mul hti, hn.mul htb⟩

theorem of_integralBound (h : X.IntegralBound ι E β)
    (he : ∀ᶠ v in degreeOne F, ∃ t, X.char v.aFrob = ι t ∧ y v.aFrob = ι' t) :
    Match ι ι' E β (degreeOne F) X.char y := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨h.finite, h.nonneg, C, hC, ?_⟩
  filter_upwards [hb, he] with v hv he'
  obtain ⟨t, ht, hx, h⟩ := hv
  obtain ⟨s, hs, hy⟩ := he'
  obtain rfl := ι.injective (hx.symm.trans hs)
  exact ⟨_, ht, hx, hy, h⟩

theorem of_roots (hf : FiniteDimensional ℚ E) (hb : 0 ≤ β)
    (hr : ∀ᶠ v in l, ∀ t ∈ X.aFrobRoots v, IsIntegral ℤ t ∧ AllNormLe t ((v.q : ℝ) ^ β))
    (he : ∀ᶠ v in l, ∃ t ∈ E, X.aFrobTrace v = ι t ∧ Y.aFrobTrace v = ι' t) :
    Match ι ι' E β l X.char Y.char := by
  refine ⟨hf, hb, X.dim, by positivity, ?_⟩
  filter_upwards [hr, he] with v hv he'
  obtain ⟨t, ht, hx, hy⟩ := he'
  refine ⟨t, ht, hx, hy, ?_, ?_⟩
  · have h := FRep.integral_aFrobTrace_of_roots fun t ht => (hv t ht).1
    rw [hx] at h
    exact (isIntegral_algHom_iff ι.toIntAlgHom ι.injective).mp h
  · rw [← allNormLe_map_iff ι, ← hx]
    exact FRep.bound_aFrobTrace_of_roots fun t ht => (hv t ht).2

end Match

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
