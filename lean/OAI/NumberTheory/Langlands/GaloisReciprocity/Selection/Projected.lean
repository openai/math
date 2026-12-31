module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.CoreArchAPI

import OAI.NumberTheory.Langlands.GaloisReciprocity.Approximation
import OAI.NumberTheory.Langlands.Param.Factors

/-!
# Selecting a putative constituent before proving Satake equality

Shared by ascent and descent. Compare against all matching pairs using
the pairing. Existence follows from approximation and isometry in the
weight under consideration, when those are available. To verify its
identity in a target category through an adjunction, it suffices to have
full lifting over that category and preservation of matches both ways.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}


namespace Selection

variable [PeriodRings] {w : ℤ}

variable (ι) in
/-- Test representation, not necessarily liftable. -/
structure Good (w : ℤ) (X : FRep (QpBar p) (AbsGal F)) : Prop where
  ss : X.Semisimple
  geom : X.Geometric
  wt : X.HasWeight ι w

variable (K e ι w)

/-- Weak theorem limited to one comparison, one weight; even
semisimple input suffices. -/
def Full : Prop :=
  ∀ {X : FRep (QpBar p) (AbsGal F)}, Good ι w X → Liftable K e ι X

variable {K e}

/-- A matched test representation. -/
structure Test (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e)) : Prop extends
    Good ι w X where
  sat : Satake ι X P


/-- Occurrence in a test, and projection identity against all tests. -/
structure Projected (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e)) : Prop extends
    Good ι w X where
  occurs : ∃ Y Q, Test ι w Y Q ∧ P ≤ Q
  pairing : ∀ {Y Q}, Test ι w Y Q → Q.homDim P = Y.homDim X

variable (K e) in
/-- The isometry identity, only testing matches. -/
def PairLaw : Prop :=
  ∀ {X Y} {P Q : Param (ZF K e)}, Test ι w Y Q → Test ι w X P →
    Q.homDim P = Y.homDim X

variable {ι w}

/-- Existence via approximation. -/
lemma exists_projected (hX : Good ι w X) (hpair : PairLaw K e ι w)
    (h : ∀ s : Finset (FRep (QpBar p) (AbsGal F)), (∀ Y ∈ s, Good ι w Y) →
      ∃ Z, ∃ R : Param (ZF K e), Test ι w Z R ∧ Z.homDim X = 1 ∧
        ∀ Y ∈ s, Y.homDim Z = Y.homDim X) :
    ∃ P : Param (ZF K e), P.Simple ∧ Projected ι w X P := by
  classical
  let A := Param (ZF K e)
  let M := {z : _ × A // Test ι w z.1 z.2}
  obtain ⟨P, ⟨m,hP⟩, hf⟩ := overlap_approximation
      (fun m : M => m.val.2.factors) (fun m => m.val.1.homDim X) (by
        intro s
        obtain ⟨Z,R,hZ,hZX,hs⟩ := h (s.image fun m => m.val.1)
          (by
            intro Y hY
            obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hY
            exact m.property.toGood)
        refine ⟨⟨(Z,R),hZ⟩, hZX, fun m hm => ?_⟩
        rw [← hs _ (Finset.mem_image_of_mem _ hm), ← hpair m.property hZ,
          Param.homDim_eq_sum]
        simp only [overlap,Param.mult_eq_count])
  obtain ⟨hs,hle⟩ := Param.mem_factors.mp hP
  refine ⟨P,hs,hX,⟨_,_,m.property,hle⟩, fun {Y Q} hY => ?_⟩
  rw [Param.homDim_comm, ← hs.mult_eq_homDim,Param.mult_eq_count]
  exact hf ⟨(Y,Q),hY⟩

lemma Test.projected (h : Test ι w X P) (hpair : PairLaw K e ι w) : Projected ι w X P :=
  ⟨h.toGood,⟨_,_,h,le_rfl⟩,fun hY => hpair hY h⟩

section
variable [SatakeAPI K]

lemma Test.weight (h : Test ι w X P) : P.HasWeight w :=
  (h.sat.hasWeight_iff _).mpr h.wt

lemma Projected.weight (h : Projected ι w X P) : P.HasWeight w :=
  let ⟨_,_,h',hle⟩ := h.occurs; h'.weight.of_le hle

variable [LiftAPI K]

omit [SatakeAPI K] in
lemma Full.exists_test (hf : Full K e ι w) (hX : Good ι w X) :
    ∃ P : Param (ZF K e), Test ι w X P :=
  ⟨_,hX,(hf hX).satake⟩


lemma Full.pairLaw (hf : Full K e ι w) : PairLaw K e ι w := by
  intro X Y P Q hy hx
  rw [← hy.sat.aut_eq,← hx.sat.aut_eq]
  exact (hf hy.toGood).homDim (hf hx.toGood) hy.ss hx.ss

lemma Full.select (hf : Full K e ι w) (h : Test ι w X P) (hle : Q ≤ P) :
    ∃ Y, Test ι w Y Q := by
  have hw := h.weight.of_le hle
  rw [← h.sat.aut_eq] at hle
  obtain ⟨Y,hg,hs,hsat⟩ := ((hf h.toGood).select hle).semisimple
  exact ⟨Y,⟨hs,hg,(hsat.hasWeight_iff _).mp hw⟩,hsat⟩

lemma Full.projected_le (hf : Full K e ι w) (h : Projected ι w X P) (h' : Projected ι w X Q) :
    P ≤ Q := by
  obtain ⟨Y,R,hY,hle⟩ := h.occurs
  rw [Param.le_iff_homDim]
  intro A hA
  by_cases hpos : 0 < A.homDim P
  · obtain ⟨_,hz⟩ := hf.select hY ((hA.le_iff.mpr hpos).trans hle)
    rw [h.pairing hz,h'.pairing hz]
  · omega

/-- Recognizing a projection by pairings. -/
lemma Full.test (hf : Full K e ι w) (h : Projected ι w X P) : Test ι w X P := by
  obtain ⟨Q,hQ⟩ := hf.exists_test h.toGood
  have h' := hQ.projected hf.pairLaw
  exact le_antisymm (hf.projected_le h h') (hf.projected_le h' h) ▸ hQ


end

variable {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}

/-- Adjunction principle. Use for tensoring by matched twists, and
restriction and induction. Here `f`, `g` are operations on representations
and parameters, respectively. The adjoints need only be exhibited on matched
tests (`hadj`), typically by twisting dually, or switching Res ↔ Ind. -/
lemma Projected.map (h : Projected ι w X P)
    {w' : ℤ}
    (f : FRep (QpBar p) (AbsGal F) → FRep (QpBar p) (AbsGal E))
    (g : Param (ZF K e) → Param (ZF K e'))
    (hg : ∀ {Y}, Good ι w Y → Good ι w' (f Y))
    (hs : ∀ {Y Q}, Test ι w Y Q → Satake ι (f Y) (g Q))
    (hmono : Monotone g)
    (hadj : ∀ {Z R}, Test ι w' Z R →
      ∃ Y Q, Test ι w Y Q ∧
        Z.homDim (f X) = Y.homDim X ∧ R.homDim (g P) = Q.homDim P) :
    Projected ι w' (f X) (g P) := by
  obtain ⟨Y,Q,hY,hle⟩ := h.occurs
  refine ⟨hg h.toGood, ⟨_,_, ⟨hg hY.toGood, hs hY⟩, hmono hle⟩, fun hZ => ?_⟩
  obtain ⟨_,_,ht,e₁,e₂⟩ := hadj hZ
  rw [e₁,e₂,h.pairing ht]

end Selection
end OAI.NumberTheory.Langlands.GaloisReciprocity
