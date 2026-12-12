module

public import OAI.NumberTheory.Vojta.FixedRank.Statements
public import OAI.NumberTheory.Vojta.Comparison.Variety
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BundleProperties

/-!
# Comparing canonical bundles

On a smooth proper integral variety in characteristic zero, the cotangent
sheaf has rank equal to the Krull dimension. Consequently requiring this
equality gives the same predicate on log canonical bundles, and so the same
choice of bundle, for a normal crossings divisor.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.FixedRank

open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ sp k} {M : X.Modules}

lemma Canonical.forget_rank (h : Canonical π M) : Vojta.Canonical π M := by
  obtain ⟨l, n, A, _, h⟩ := h
  exact ⟨l, n, A, h⟩

variable [CharZero k] [IsIntegral X]

lemma canonical [IsProper π] [Smooth π] :
    Canonical π (sheaf (Geometry.canonical π)) := by
  obtain ⟨n, A, d, h, l, a, hA⟩ := (Geometry.logMeaning π).canonical
  exact ⟨(Comparison.represents_sheaf _).line, n, A, d, h, l, ⟨a.app, a.natural⟩,
    fun N b => hA N ⟨b.app, b.natural⟩⟩

lemma logCanonical_iff [IsProper π] [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsLogCanonicalBundle π D M ↔ Vojta.IsLogCanonicalBundle π D M := by
  constructor
  · rintro ⟨K, B, k, b, i⟩
    exact ⟨K, B, k.forget_rank, b, i⟩
  · rw [Comparison.logCanonical_iff h]
    obtain ⟨_, eff, e⟩ := Comparison.divisor π h
    let L := Geometry.canonical π
    let B := Geometry.cartierLine D
    have eq : Geometry.logCanonical π D.support = L * B :=
      congrArg (fun I => L * Geometry.cartierLine I) e.symm
    rw [eq]
    rintro ⟨i⟩
    obtain ⟨j⟩ := (Comparison.represents_sheaf L).mul (Comparison.represents_sheaf B)
    exact ⟨_, _, canonical, (Comparison.lineOf_iff eff).mpr (Comparison.represents_sheaf _),
      ⟨i ≪≫ j.symm⟩⟩

lemma logCanonicalBundle_eq (π : X ⟶ sp k) [IsProper π] [Smooth π] {D : X.IdealSheafData}
    (h : HasNormalCrossings D) : logCanonicalBundle π D = Vojta.logCanonicalBundle π D := by
  have eq : IsLogCanonicalBundle π D = Vojta.IsLogCanonicalBundle π D :=
    funext fun _ => propext (logCanonical_iff h)
  unfold logCanonicalBundle Vojta.logCanonicalBundle
  rw [eq]

theorem represents_logCanonicalBundle (π : X ⟶ sp k) [IsProper π] [Smooth π]
    {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    Comparison.Represents (Geometry.logCanonical π D.support) (logCanonicalBundle π D) := by
  rw [logCanonicalBundle_eq π h]
  exact Comparison.represents_logCanonicalBundle π h

lemma logFacts (π : X ⟶ sp k) [IsProper π] [Smooth π] : LogFacts π where
  snc := (Comparison.logFacts π).snc
  empty := (Comparison.logFacts π).empty
  empty_log L h := by
    have f := Comparison.logFacts π
    rw [logCanonicalBundle_eq π (f.snc _ f.empty)]
    exact f.empty_log L h.forget_rank
  divisor := (Comparison.logFacts π).divisor
  geometric := (Comparison.logFacts π).geometric
  canonical D h := by
    rw [logCanonicalBundle_eq π h]
    obtain ⟨line, unique⟩ := (Comparison.logFacts π).canonical D h
    exact ⟨line, fun L => (logCanonical_iff h).trans (unique L)⟩

theorem variety (π : X ⟶ sp k) [IsProper π] : VarietyFacts π where
  dim := (Comparison.variety π).dim
  finite := (Comparison.variety π).finite
  positivity := (Comparison.variety π).positivity
  log _ := logFacts π

end OAI.NumberTheory.Vojta.FixedRank
