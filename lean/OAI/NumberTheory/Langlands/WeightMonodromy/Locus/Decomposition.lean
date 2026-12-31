module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Locus.Parameter
public import OAI.NumberTheory.Langlands.WeightMonodromy.ZStatement
public import OAI.NumberTheory.Langlands.LocalWD.Away.Parameter
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import OAI.NumberTheory.Langlands.FRep.LocBasic

/-!
# The semisimple locus in the decomposition group
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Locus

open ArithmeticGeometry.Langlands

open _root_.NumberField

@[expose] public section

/-- Cyclotomic character in the coefficient field. -/
noncomputable def cyclotomic (K : Type) [Field K] (p : ℕ) [Fact p.Prime] :
    AbsGal K →* QpBar p :=
  (algebraMap ℚ_[p] (QpBar p)).toMonoidHom.comp (cycloQ K p).toMonoidHom

/-- P7 FS:reduction:locus, with arbitrary nontrivial cyclotomic cocycle
in place of an extension of a tame character. Such parameters always exist. -/
def Theorem [LocalWDData] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) (_ : X.TraceOK)
    (t : ℤ) (ι : AlgClosure ℚ →+* QpBar p)
    (E : IntermediateField ℚ (AlgClosure ℚ)) (C : ℝ),
    (X.tate t).ArithmeticBound ι E C →
    ∀ (v : FinPlace F), v.p.val ≠ p →
      let χ := cyclotomic v.Comp p
      (∃ c, Parameter χ c) ∧
      ∀ c, Parameter χ c → ∀ g,
        Module.End.IsSemisimple ((X.loc v).ρ g) ↔ χ g ≠ 1 ∨ c g • (X.wd v).N = 0

end

open LocalWeil LocalWD.Away WeilDegree

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]

private lemma norm_char (h : (resChar K).val ≠ p) (w : LocalWeil K) :
    cyclotomic K p (toGalois K w) = normChar _ _ w := by
  change algebraMap ℚ_[p] _ (cycloQ K p _) = _
  rw [cycloQ_of_degree h (deg w) (degree_toGalois w), map_zpow₀, map_natCast, normChar_apply]
  rfl

private lemma kummer (h : (resChar K).val ≠ p) (s : KummerSystem K p) (hs : ‖s.x‖ < 1) :
    Parameter (cyclotomic K p) (fun g => incl (s.c g)) where
  continuous :=
    have hi : Isometry ((↑) : ℤ_[p] → ℚ_[p]) := Isometry.of_dist_eq fun _ _ => rfl
    (continuous_algebraMap _ _).comp (hi.continuous.comp s.continuous)
  mul g g' := by rw [s.mul, map_add, map_mul]; rfl
  nonzero := by
    obtain ⟨w, hw, he⟩ := ((isParameter s hs (norm_char h)).frequently.and_eventually
      (norm_eventually (k := QpBar p))).exists
    exact ⟨toGalois K w, (norm_char h w).trans he, hw⟩

public theorem prove [LocalWDData] (h : FrobeniusSemisimplicity)
    (hD : ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime], (resChar K).val ≠ p →
      ∀ (Y : FRep (QpBar p) (AbsGal K)), Y.IsContinuous →
        ∀ s : KummerSystem K p, ‖s.x‖ < 1 →
          Realizes (parameter s) (Y.comp (toGalois K).toMonoidHom) Y.localWD) :
    Theorem := by
  intro F _ _ p _ X hX t ι E C hb v hv χ
  obtain ⟨s, hx⟩ := KummerSystem.exists_system (p := p) _ (uniformizer v.Comp).ne_zero
  have hs : ‖s.x‖ < 1 := by rw [hx]; exact norm_uniformizer_lt_one _
  have hn : (resChar v.Comp).val ≠ p := by rwa [v.resChar_comp]
  have hk := kummer hn s hs
  refine ⟨⟨_, hk⟩, fun c hc => ?_⟩
  have hχ : Continuous χ := (continuous_algebraMap _ _).comp (cycloQ _ _).continuous
  exact criterion (i := (toGalois _).toMonoidHom) hc (denseRange_toGalois _) hχ
    (norm_char hn) hk.continuous (fun Y => Y.localWD)
    (fun Y hY => hD hn Y hY s hs) (hX.isContinuous.loc v)
    (h X hX t ι E C hb v hv _ (by rw [deg_frob]; decide))

end OAI.NumberTheory.Langlands.WeightMonodromy.Locus
