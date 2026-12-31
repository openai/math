module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Instances.Real.Lemmas
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Rank ultraproducts

`RankUL U L T` exhibits a ranked system T as a metric ultraproduct along an ultrafilter U.
We take even unranked inputs: L i is a length on system S i (usually monotone). For ranked
inputs use the shorthand `RankPP.UL U S T`. Classes `cls` of raw sequences.

Existence when lengths are monotone and bounded on each wire, completeness, etc. elsewhere.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Filter Topology

variable {C : Ac} {I : Type*} {S : I → RawPP C}

/-- Exhibit T as rank ultraproduct. -/
structure RankUL (U : UFrame I) (L : ∀ i, (S i).Length ℝ) (T : RankPP C ℝ) where
  cls {X} : (∀ i, (S i).pred X) → T.pred X
  surj {X} : Function.Surjective (@cls X)
  tendsto_len {X} (p : ∀ i, (S i).pred X) : Tendsto (fun i => L i (p i)) U.f (𝓝 (T.len (cls p)))
  cls_top {X} : @cls X (fun _ => ⊤) = ⊤
  cls_bot {X} : @cls X (fun _ => ⊥) = ⊥
  cls_sup {X} (p q : ∀ i, (S i).pred X) : cls (fun i => p i ⊔ q i) = cls p ⊔ cls q
  cls_inf {X} (p q : ∀ i, (S i).pred X) : cls (fun i => p i ⊓ q i) = cls p ⊓ cls q
  cls_map {X Y} (f : Mor X Y) (p) : cls (fun i => (S i).map f (p i)) = T.map f (cls p)
  cls_pre {X Y} (f : Mor X Y) (p) : cls (fun i => (S i).pre f (p i)) = T.pre f (cls p)

/-- Rank ultraproduct of ranked systems. -/
abbrev RankPP.UL (U : UFrame I) (S : I → RankPP C ℝ) (T : RankPP C ℝ) :=
  RankUL U (fun i => (S i).len) T

/-- Finiteness condition for the ultraproduct. -/
def RankUL.Bdd (U : UFrame I) (L : ∀ i, (S i).Length ℝ) : Prop :=
  ∀ X, ∃ c, ∀ᶠ i in U.f, L i (⊤ : (S i).pred X) ≤ c

/-- Finiteness for ranked systems. -/
abbrev RankPP.Bdd (U : UFrame I) (S : I → RankPP C ℝ) :=
  RankUL.Bdd U (fun i => (S i).len)

namespace RankUL

attribute [simp] cls_top cls_bot cls_sup cls_inf cls_map cls_pre

variable {U : UFrame I} {L : ∀ i, (S i).Length ℝ} {T : RankPP C ℝ} (Q : RankUL U L T)
  {X : C}

theorem tendsto_gap (p q : ∀ i, (S i).pred X) :
    Tendsto (fun i => (L i).gap (p i) (q i)) U.f (𝓝 (T.len.gap (Q.cls p) (Q.cls q))) := by
  unfold RawPP.Length.gap
  rw [← cls_inf]
  exact (Q.tendsto_len p).sub (Q.tendsto_len _)

theorem tendsto_dist (p q : ∀ i, (S i).pred X) :
    Tendsto (fun i => (L i).dist (p i) (q i)) U.f (𝓝 (T.len.dist (Q.cls p) (Q.cls q))) := by
  unfold RawPP.Length.dist
  rw [← cls_sup, ← cls_inf]
  exact (Q.tendsto_len _).sub (Q.tendsto_len _)

variable {p q : ∀ i, (S i).pred X}

theorem eq_iff : Q.cls p = Q.cls q ↔ Tendsto (fun i => (L i).dist (p i) (q i)) U.f (𝓝 0) := by
  rw [← T.strict.dist_eq_zero]
  exact ⟨fun h => h ▸ Q.tendsto_dist p q, tendsto_nhds_unique (Q.tendsto_dist p q)⟩

theorem le_iff : Q.cls p ≤ Q.cls q ↔ Tendsto (fun i => (L i).gap (p i) (q i)) U.f (𝓝 0) := by
  rw [← T.strict.gap_eq_zero]
  exact ⟨fun h => h ▸ Q.tendsto_gap p q, tendsto_nhds_unique (Q.tendsto_gap p q)⟩

theorem cls_congr (h : ∀ᶠ i in U.f, p i = q i) : Q.cls p = Q.cls q := by
  rw [eq_iff]
  exact tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi])

theorem cls_le (h : ∀ᶠ i in U.f, p i ≤ q i) : Q.cls p ≤ Q.cls q := by
  rw [le_iff]
  exact tendsto_const_nhds.congr' (h.mono fun _ hi => ((L _).gap_of_le hi).symm)

end RankUL
end OAI.NumberTheory.Langlands
