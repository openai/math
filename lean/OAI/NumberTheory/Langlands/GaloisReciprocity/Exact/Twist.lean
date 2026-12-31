module

import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Exact.Effective
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Weak
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Match
import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.WD.StringGrade
import OAI.NumberTheory.Langlands.WDRoots
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.WDEulerOps

/-!
# Effective twist result
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

open Langlands

open Langlands.FRep _root_.Polynomial _root_.Filter Langlands.WeilDegree
local notation "Q" => AlgClosure ℚ

variable {F : Type} [Field F] [NumberField F]

open _root_.NumberField Langlands.GlobalLanglandsGroup Langlands.WeightMonodromy

private theorem balanced {l : Multiset HodgeBlock} {L : Multiset ℤ} {k : ℕ}
    (h : HodgeBlock.Presents l 1 (-1) L k) :
    L.card = 2 * k := by
  rw [← h.plus, ← h.labels]
  have a (B) (hb : B ∈ l) : B.labels.card = 2 * B.plus := by
    have d := h.degree B hb
    have w := h.weight B hb
    cases B
    · simp [HodgeBlock.weight] at w; omega
    · rfl
    · simp [HodgeBlock.degree] at d
  clear h
  induction l using Multiset.induction with
  | empty => simp
  | cons B l ih =>
    simp [a B (by simp), ih (fun C c => a C (by simp [c])), mul_add]

variable [PeriodRings] [GeoAPI] {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}


private theorem labels (g : X.Geometric) :
    ∀ᶠ n : ℤ in atTop, (X.tate n).HTRange 0 (2*n+1) := by
  have : ∀ᶠ n : ℤ in atTop, ∀ τ, ∀ a ∈ (X.ht τ).toFinset, a+n ∈ Set.Icc 0 (2*n+1) := by
    refine eventually_all.mpr fun τ => ((X.ht τ).toFinset.finite_toSet.eventually_all).mpr ?_
    intro a _
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (-a)] with n h h'
    constructor <;> omega
  filter_upwards [this] with n h τ a ha
  rw [g.ht_tate] at ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  exact h τ b (by simpa)

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

private theorem parity [Weak K] [ArchMatch K] (g : X.Geometric) (s : X.Simple)
    {ι} (w : X.HasWeight ι (-1)) (v : InfinitePlace F) (hv : v.IsReal) :
    X.dim = 2 * X.plusDim v := by
  let e := ClosureHom.of (algebraMap ℚ F)
  obtain ⟨_,_,m⟩ := (Weak.lift K e ι g).match_simple s (.refl _)
  obtain ⟨a,b⟩ := ArchMatch.spec (K:=K) e g w
  have h := (hodge_present v a b (satake_aut ⟨_,m⟩).dim).1
  rw [v.absDegree_comp, InfinitePlace.mult, ite_eq_left hv] at h
  simpa only [archHT, g.ht_card] using balanced h

variable [LocalWDData] [LocalWDTheory]

omit [GeoAPI] in
private theorem roots_twist (g : X.Geometric) (v : FinPlace F) (n : ℤ) :
    (poly (X.tate n) v).roots =
    (poly X v).roots.map (fun x => (v.q : QpBar p)^n * x) := by
  change ((X.tate n).wd v).r.roots _ = _
  rw [(g.wd_tate n v).r.roots]
  change ((X.wd v).r.tateWeil n).roots _ = _
  rw [roots_tateWeil, deg_frob, one_mul]
  have : WeilDegree.q (LocalWeil v.Comp) = v.q := v.resCard_comp
  rw [this]
  rfl


variable [GlobalWeightMonodromy]

omit [GeoAPI] [LocalWDTheory] in
private theorem effective_bound (g : X.Geometric) (s : X.Simple)
    {n : ℤ} (hw : X.arithWeight = (2*n+1 : ℚ)) (hr : X.HTRange 0 (2*n+1))
    (v : FinPlace F) (u : (X.wd v).Unramified)
    (j : Q →+* QpBar p) (x : Q) (hx : j x ∈ (X.wd v).r.roots (frob _)) :
    x ≠ 0 ∧ IsIntegral ℤ x ∧ IsIntegral ℤ ((v.q : Q) ^ (2*n+1) / x) ∧
      HasAllNorm x ((v.q : ℝ) ^ ((2*n+1) / 2 : ℝ)) := by
  have w := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace g v
  obtain ⟨a,b⟩ := w.integral hr (frob _) (by simp) _ hx
  have ii {y} : IsIntegral ℤ (j y) → IsIntegral ℤ y :=
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).mp
  refine ⟨?_, ii (by simpa using a), ii (by simpa using b), (hasAllNorm_map_iff j).mp ?_⟩
  · rintro rfl; simp at hx
  · have e := (X.wd v).gr_of_N_eq_zero u.1 0
    rw [ite_eq_left rfl] at e
    rw [← e.roots] at hx
    simpa [hw] using (w.pure s).graded _ _ _ hx

include K
theorem effectiveTwist [Weak K] [ArchMatch K] [GeoWeightPurity] :
    EffectiveTwist where
  result {F _ _ p _} X g s w₀ := by
    obtain ⟨ι⟩ := exists_padic_complex_equiv p
    obtain ⟨k,w⟩ := g.simple_weight s ι
    have := g.arithWeight_eq w s.dim_pos
    rw [w₀] at this
    have : k = -1 := by exact_mod_cast (show (k:ℚ) = -1 by linarith)
    subst k
    refine ⟨parity K g s w, ?_⟩
    filter_upwards [labels g] with n hr
    have ss : (X.tate n).Simple := s.twist _
    have gg := g.tate n
    have aw := gg.arithWeight_eq (w.tate n) ss.dim_pos
    push_cast at aw
    refine ⟨gg,hr,?_⟩
    intro j E field v u
    have un := (g.wd_tate n v).unramified_iff.mpr ((WD.unramified_tate _ _).mpr u)
    obtain ⟨B,e,c⟩ := twist_roots_model (poly X v) j (field.wd v _) v.q n
    rw [← roots_twist g] at e
    refine ⟨un,B,e,effectiveRoots ?_ c ?_⟩
    · rw [← B.card_map j, e]
      change (((X.tate n).wd v).r.roots _).card = _
      rw [FRep.card_roots, gg.wd_dim]
      rfl
    · intro x hx
      apply effective_bound gg ss (by linarith) hr v un j
      change _ ∈ (poly (X.tate n) v).roots
      rw [← e]
      exact Multiset.mem_map.mpr ⟨_,hx,rfl⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Exact
