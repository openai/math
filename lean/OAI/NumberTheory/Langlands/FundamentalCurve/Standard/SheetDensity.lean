module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StandardCanvas

/-!
# Density on covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard
open Sites CategoryTheory

/-!
Taking the pullback of a finite cover along F. In associated frames over
a test X the cover splits, so opens/equations on the cover mean a family of
opens/ideals, one per sheet, compatible with pullback along arrows.
This compatibility is pointwise up to permuting indices by the sheet
transition. For ideals it's checked at each stalk after extending.
The density properties are that pullback detects such families being
empty/zero. Since a pullback cover is used, testing that on a test X
of the source is just checking all sheets of F(X).

We work with the even weaker law for equations requiring only equivalence
of stalkwise vanishing under pullback and reindexing.
-/

variable {k : Type} [Field k] {D E : Display k}

/-- Zero stalk of an ideal, elementwise version. -/
def ZeroStalk {R : Type} [CommRing R] (x : PrimeSpectrum R) (I : Ideal R) : Prop :=
  ∀ a ∈ I, ∃ b ∉ x.asIdeal, b * a = 0

/-- Both density properties after pullback to any finite sheet cover. -/
structure CoversDensity (F : DisplayMap D E) : Prop where
  patch {S : Type} [Finite S] (Q : Sheet E S) (U : (X : E.Test) → S → affOpen X.base)
      (law : ∀ {X Y} (f : X ⟶ Y) x i,
        x ∈ U X (Q.trans f x i) ↔ locMap f x ∈ U Y i)
      (e : ∀ X i, U (F.obj X) i = ⊥) :
    ∀ Y i, U Y i = ⊥
  eqn {S : Type} [Finite S] (Q : Sheet E S) (I : (X : E.Test) → S → Ideal X.base.unop)
      (law : ∀ {X Y} (f : X ⟶ Y) x i,
        ZeroStalk x (I X (Q.trans f x i)) ↔ ZeroStalk x ((I Y i).map (coeff (baseMap f))))
      (e : ∀ X i, I (F.obj X) i = ⊥) :
    ∀ Y i, I Y i = ⊥

private theorem stalk_chart {R : Type} [CommRing R] {I : Ideal R} :
    I = ⊥ ↔ ∀ x, ZeroStalk x I := by
  constructor
  · rintro rfl x a ha
    exact ⟨1, x.isPrime.one_notMem, by rw [one_mul, show a = 0 from ha]⟩
  intro h
  refine bot_unique fun a ha => ?_
  let J : Ideal R :=
    { carrier := {b | b * a = 0}
      add_mem' := fun h h' => by simp only [Set.mem_ofPred] at *; rw [add_mul,h,h',add_zero]
      zero_mem' := zero_mul a
      smul_mem' := fun r _ h => by
        simp only [Set.mem_ofPred] at *; rw [smul_eq_mul,mul_assoc,h,mul_zero] }
  have e : J = ⊤ := by
    by_contra ne
    obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal J ne
    obtain ⟨b,bm,hb⟩ := h ⟨m,hm.isPrime⟩ a ha
    exact bm (le hb)
  have z : 1 * a = 0 := show 1 ∈ J from e.symm ▸ trivial
  exact (one_mul _).symm.trans z

theorem DominatesByChart.covers {F : DisplayMap D E} (d : DominatesByChart F) :
    CoversDensity F where
  patch Q U law e Y i := by
    have dense := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (coeff (baseMap d.test)).toRingHom).mpr
        (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp d.injective).le bot_le)
    apply bot_unique
    intro y hy
    let a := (d.reaches Y).some
    let j := (Q.trans a y)⁻¹ i
    have ht := (law a y j).mp (by simpa [j] using hy)
    obtain ⟨x,hx⟩ := dense.exists_mem_open (U d.y j).isOpen ⟨_,ht⟩
    have := (law d.test x j).mpr hx
    rw [e] at this
    exact this
  eqn Q I law e Y i := by
    have base (j) : I d.y j = ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective d.injective).mp
        (stalk_chart.mpr (fun x => (law d.test x j).mp (stalk_chart.mp (e ..) x)))
    apply stalk_chart.mpr
    intro y
    let a := (d.reaches Y).some
    have h := (law a y ((Q.trans a y)⁻¹ i)).mpr (stalk_chart.mp (by rw [base,Ideal.map_bot]) y)
    simpa using h

theorem Canvas.coversDensity (C : Canvas k) {i j : Shape.Timed} (f : i ⟶ j) :
    CoversDensity (C.span.map f) := (C.chartDominates f).covers

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
