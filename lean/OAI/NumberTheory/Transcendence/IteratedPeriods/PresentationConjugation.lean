module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PrimitivePeriodFamilies
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CellRecipe
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConjugateSystems
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricSystemFacts
import OAI.NumberTheory.Transcendence.IteratedPeriods.ConjugateRealizationTheory
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-!
# Conjugation of locally presented period systems

When the cohomology recipe comes from actual cells, a local period
presentation at one point gives a conjugate realization at every
conjugate point.
-/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups
open Filter Topology

variable {K K' L : IntermediateField ℚ ℂ} {A : Type} [CommRing A] [Algebra K A]
  {T n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {σ : GalC} {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n}
  {Y : T → RSys ⊤ HT m} {b : Matrix m n ℂ} {d : Matrix m n A}
  {t u : T}

public lemma RespectsPeriodRealizations.isHom_restrict (h : RespectsPeriodRealizations x X Y b d)
    (hx : ∀ a, x t a ∈ K') :
    ((X t).restrict K' id).IsHom ((Y t).restrict K' id) b := by
  refine ⟨(h t).1.rat, ?_, (h t).1.comm⟩
  change IsRationalPoint K' ((X t).dR (Y t) b)
  rw [(h t).2]
  intro τ hτ
  exact Matrix.ext fun i j => hτ ⟨_,hx (d i j)⟩

private lemma RespectsPeriodRealizations.snd (h : RespectsPeriodRealizations x X Y b d)
    (hx : ∀ a, x t a ∈ K') (hf : ConjugateField σ K' L)
    (he : ∀ a, σ (x t a) = x u a) :
    ((X u).restrict L id).IsHom ((Y u).restrict L id) b :=
  h.isHom_restrict fun a => he a ▸ (hf _).mp (hx a)

public lemma RespectsPeriodRealizations.map_dR_eq (h : RespectsPeriodRealizations x X Y b d) (he : ∀ a, σ (x t a) = x u a) :
    twist σ ((X t).dR (Y t) b) = (X u).dR (Y u) b := by
  rw [(h t).2, (h u).2]
  exact Matrix.ext fun _ _ => he _

private lemma localizePoint_eq_div {f : A} (t : {t // x t f ≠ 0}) {y : Localization.Away f}
    {a : A} {m : ℕ} (ha : y * algebraMap A _ f ^ m = algebraMap A _ a) :
    localizePoint x f t y = x t a / x t f ^ m := by
  rw [eq_div_iff (pow_ne_zero _ t.2)]
  simpa only [_root_.map_mul, _root_.map_pow, localizePoint_algebraMap] using congrArg (localizePoint x f t) ha

public lemma exists_localization_for_conjugatePoints (s : Set A) (cover : Ideal.span s = ⊤)
    (he : ∀ a, σ (x t a) = x u a) (hx : ∀ a, x t a ∈ K') :
    ∃ f ∈ s, ∃ (ht : x t f ≠ 0) (hu : x u f ≠ 0),
      (∀ y, σ (localizePoint x f ⟨t,ht⟩ y) = localizePoint x f ⟨u,hu⟩ y) ∧
      ∀ y, localizePoint x f ⟨t,ht⟩ y ∈ K' := by
  obtain ⟨f,hf,ht⟩ : ∃ f ∈ s, x t f ≠ 0 := by
    by_contra! h
    have hker : Ideal.span s ≤ RingHom.ker (x t) := Ideal.span_le.mpr fun f hf => h f hf
    rw [cover] at hker
    have : x t 1 = 0 := hker trivial
    simp at this
  have hu : x u f ≠ 0 := by simpa only [← he, ne_eq, map_eq_zero] using ht
  refine ⟨f,hf,ht,hu,fun y => ?_, fun y => ?_⟩
  · obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj f y
    rw [localizePoint_eq_div _ ha, localizePoint_eq_div _ ha, map_div₀, _root_.map_pow]
    exact congrArg₂ _ (he a) (congrArg (· ^ m) (he f))
  · obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj f y
    rw [localizePoint_eq_div _ ha]
    exact K'.div_mem (hx a) (pow_mem (hx f) _)

variable [TopologicalSpace T] [GeometricSystemFacts] {R : SystemRecipe}

public theorem LocalPeriodPresentation.isConjugateRealization (h : LocalPeriodPresentation (primitivePeriodFamilies R) x X) (acc : R.IsAccurate)
    (hσ : Fixes σ qbar) (he : ∀ a, σ (x t a) = x u a)
    (hK : qbar ≤ K') (hx : ∀ a, x t a ∈ K') (hf : ConjugateField σ K' L) :
    IsConjugateRealization σ ((X t).restrict K' id) ((X u).restrict L id) := by
  induction h with
  | basic h =>
    obtain ⟨_,_,_,_,_,_,r,q,hr,eq,ed,ex,ey⟩ := acc (IsPrimitivePeriodFamily.conjugate h _ _ _ _ hσ he hK hx)
    rw [ex,ey]
    exact IsConjugateRealization.cell hf r q hr eq ed
  | tate => exact IsConjugateRealization.tate hf
  | unit => exact IsConjugateRealization.unit hf
  | sum _ _ ih jh => exact (ih he hx).sum (jh he hx)
  | tens _ _ ih jh => exact (ih he hx).tens (jh he hx)
  | dual _ ih => exact (ih he hx).dual
  | sub _ h hi _ ih =>
    exact (ih he hx).mono (h.isHom_restrict hx) (h.snd hx hf he) (h.map_dR_eq he) hi
  | quot _ h hs _ ih =>
    exact (ih he hx).epi (h.isHom_restrict hx) (h.snd hx hf he) (h.map_dR_eq he) hs
  | pull _ g _ eq ih =>
    apply ih
    · intro a; rw [eq, eq]; exact he (g a)
    · intro a; rw [eq]; exact hx (g a)
  | branch _ loc ih =>
    rename_i t u
    obtain ⟨f,b,-,hb,et⟩ := loc t
    obtain ⟨g,c,-,hc,eu⟩ := loc u
    rw [et.self_of_nhds.2, eu.self_of_nhds.2]
    refine (ih (t := f t) (u := g u) ?_ ?_).changeFrames hb isRationalPoint_one hc (twist_one _)
    · rw [et.self_of_nhds.1, eu.self_of_nhds.1]
      exact he
    · rw [et.self_of_nhds.1]
      exact hx
  | glue s cover _ ih =>
    obtain ⟨f,hf,_,_,he,hx⟩ := exists_localization_for_conjugatePoints s cover he hx
    exact ih f hf he hx

public theorem LocalPeriodPresentation.geometricSystem (h : LocalPeriodPresentation (primitivePeriodFamilies R) x X) (acc : R.IsAccurate)
    (hK : qbar ≤ K') (hx : ∀ a, x t a ∈ K') :
    GeometricSystem K' ((X t).restrict K' id) :=
  (h.isConjugateRealization acc (fun _ => rfl) (u := t) (fun _ => rfl) hK hx (ConjugateField.refl _)).fst

end OAI.NumberTheory.Transcendence.IteratedPeriods
