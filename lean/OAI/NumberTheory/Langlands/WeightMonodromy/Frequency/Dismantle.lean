module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinishStatement
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-!
Suffices to treat irreducible representations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Filter PNT FRep

variable {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (w : ℤ)

def seq (X : FRep (QpBar p) (AbsGal ℚ)) (v : FinPlace ℚ) : ℂ :=
  ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι (X.aFrobTrace v)

def TraceLaw (X : FRep (QpBar p) (AbsGal ℚ)) : Prop :=
  Law (ideals ℚ) (seq ι w X) (X.tateMult w)

variable {ι w} {X Y : FRep (QpBar p) (AbsGal ℚ)}

private lemma tm : X.tateMult w =
    if 2 ∣ w then (tateLine ℚ p (w/2)).homDim X else 0 := rfl

lemma TraceLaw.iso (h : TraceLaw ι w X) (e : X.Iso Y) : TraceLaw ι w Y := by
  have ha : seq ι w X = seq ι w Y := by
    funext v
    simp [seq, aFrobTrace, e.char]
  have hm : X.tateMult w = Y.tateMult w := by
    rw [tm, tm, Iso.homDim (Iso.refl _) e]
  rwa [TraceLaw, ← ha, ← hm]

lemma TraceLaw.prod (h : TraceLaw ι w X) (h' : TraceLaw ι w Y) :
    TraceLaw ι w (X.prod Y) := by
  have ha : seq ι w (X.prod Y) = seq ι w X + seq ι w Y := by
    funext v
    simp [seq, aFrobTrace, char_prod, smul_add]
  have hm : (X.prod Y).tateMult w = X.tateMult w + Y.tateMult w := by
    rw [tm, tm, tm, homDim_prod_right]
    split <;> simp
  rw [TraceLaw, ha, hm, Nat.cast_add]
  exact Law.add h h'

lemma TraceLaw.zero : TraceLaw ι w 0 := by
  have ha : seq ι w 0 = 0 := by
    funext v
    simp [seq, aFrobTrace, char_zero]
  simp [TraceLaw, ha, tm, Law.zero]

def noTate (w : ℤ) (X : FRep (QpBar p) (AbsGal ℚ)) : Prop :=
  ∀ k : ℤ, w = 2*k → ¬ X.Iso (tateLine ℚ p k)

lemma TraceLaw.nonTate (hs : X.Simple) (h : noTate w X)
    (hp : Law (ideals ℚ) (seq ι w X) 0) : TraceLaw ι w X := by
  have hm : X.tateMult w = 0 := by
    rw [tm]
    split
    · next hd =>
        apply Simple.homDim_zero (simple_line _) hs
        exact fun e => h (w/2) (by omega) e.symm
    rfl
  rwa [TraceLaw, hm, Nat.cast_zero]

lemma TraceLaw.tate {k : ℤ}
    (hp : Law (ideals ℚ) (seq ι (2*k) (tateLine ℚ p k)) 1) :
    TraceLaw ι (2*k) (tateLine ℚ p k) := by
  have hm : (tateLine ℚ p k).tateMult (2*k) = 1 := by
    rw [tm, ite_eq_left (dvd_mul_right ..), show (2*k)/2 = k by omega]
    exact (simple_line _).homDim_self
  rwa [TraceLaw, hm, Nat.cast_one]

variable [PeriodRings] [GeoAPI]

lemma via_simple
    (h : ∀ {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
      (X : FRep (QpBar p) (AbsGal ℚ)) (w : ℤ), X.Simple → X.Geometric →
      X.arithWeight = w → noTate w X → Law (ideals ℚ) (seq ι w X) 0)
    (ht : ∀ {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (k : ℤ),
      Law (ideals ℚ) (seq ι (2*k) (tateLine ℚ p k)) 1) :
    DyadicOverQ := by
  classical
  intro p _ X ι w S hp
  have hs (Y : FRep (QpBar p) (AbsGal ℚ)) (hy : Y.Simple) (e : Y.IsSubquotient X) :
      TraceLaw ι w Y := by
    by_cases hn : noTate w Y
    · exact TraceLaw.nonTate hy hn
        (h ι Y w hy (hp.geom.of_subquotient e) (hp.weights Y hy e) hn)
    unfold noTate at hn
    push Not at hn
    obtain ⟨k,rfl,iso⟩ := hn
    exact (TraceLaw.tate (ht ι k)).iso iso.symm
  have H : TraceLaw ι w X := by
    refine Semisimple.induction
      (P := fun Y => Y.IsSubquotient X → TraceLaw ι w Y)
      hp.semisimple
      (fun _ _ e ih hY => (ih (e.isSubquotient.trans hY)).iso e)
      (fun _ => TraceLaw.zero)
      ?_ (.refl _)
    intro Y Z hY _ ih e
    have ses := ses_prod Y Z
    exact (hs Y hY (ses.isSubquotient_left.trans e)).prod
      (ih (ses.isSubquotient_right.trans e))
  have hw : seq ι w X =ᶠ[cofinite] partialTrace X ι w S := by
    have : ∀ᶠ v in cofinite, v ∉ S := by
      simp [Filter.eventually_cofinite]
    filter_upwards [this] with v hv
    simp [seq, partialTrace, hv]
  exact ⟨(Law.congr H hw).dyadic, Law.congr H hw⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
