module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.CoeffSimple
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.WD.PureTheory
import OAI.NumberTheory.Langlands.FRep.FactorBounds
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.WDTate
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.RootsExact

/-!
# Assembly of Theorem A

Twist to reduce to effective representations; assemble along simple factors.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree

section

variable [PeriodRings] [GeoAPI] [GoodPrimeTheorem]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}

theorem globalWeight (hg : X.Geometric) : GlobalWeight X where
  weight_int hs := (GoodPrimeTheorem.simple hg hs).weight_int
  common {w} hd h := by
    constructor
    · apply mul_left_cancel₀ (show (X.dim : ℝ) ≠ 0 by exact_mod_cast hd)
      refine FRep.of_simple_factors
        (fun Y => (Y.dim : ℝ) * Y.arithWeight = Y.dim * w) X ?_ ?_ ?_
      · exact fun _ _ he => by simp [he]
      · exact fun _ sq hs => by rw [h _ hs sq]
      · intro A B C e sq ha hc
        have eq : (B.dim : ℝ) * B.arithWeight =
            A.dim * (A.arithWeight : ℝ) + C.dim * (C.arithWeight : ℝ) := by
          exact_mod_cast e.dim_mul_arithWeight (hg.of_subquotient sq)
        rw [eq, ha, hc, e.dim, Nat.cast_add, add_mul]
    · obtain ⟨S, hs⟩ := X.exists_simple_sub (Nat.pos_of_ne_zero hd)
      have hw := h _ hs (X.ses_sub_quot S).isSubquotient_left
      obtain ⟨i,e⟩ := (GoodPrimeTheorem.simple (hg.sub S) hs).weight_int
      rw [← hw, e]
      exact ⟨i, by simp⟩

end

namespace Assembly

structure Operations {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W] (D : WD k W) : Prop where
  iso {E} {w} : D.Iso E → D.Pure w → E.Pure w
  tate {w} : D.Pure w → ∀ n, (D.tate n).Pure (w + 2 * n)
  graded {w} : D.Pure w → ∀ g j x, x ∈ (D.gr j).roots g →
    HasAllNorm x ((q W : ℝ) ^ ((deg g : ℝ) * (w - (j : ℝ)) / 2))
  mem_iff (g) (x) : x ∈ D.r.roots g ↔ ∃ j, x ∈ (D.gr j).roots g
  mem_tate (g) (x) (n) : x ∈ D.r.roots g →
    (q W : k) ^ (deg g * n) * x ∈ (D.tate n).r.roots g

class Helpers : Prop where
  ops {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group W] [TopologicalSpace W] [WeilDegree W] (D : WD k W) : Operations D

open Helpers

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (v : FinPlace F)

private lemma roots_all (hg : X.Geometric) (g : LocalWeil v.Comp) (P : QpBar p → Prop)
    (simple : ∀ Y : FRep _ _, Y.IsSubquotient X → Y.Geometric → Y.Simple →
      ∀ x ∈ (Y.wd v).r.roots g, P x) :
    ∀ x ∈ (X.wd v).r.roots g, P x := by
  refine wd_of_simple_factors hg v (fun D => ∀ x ∈ D.r.roots g, P x) ?_ ?_ simple
  · intro D hd
    rw [Multiset.card_eq_zero.mp ((D.r.card_roots g).trans hd)]
    simp
  · intro A B C e ha hc x hx
    rw [e.r.roots, Multiset.mem_add] at hx
    exact hx.elim (ha x) (hc x)

variable [Helpers]

omit [PeriodRings] [GeoAPI] [LocalWDTheory] in
private lemma mkPure {w} (h : (X.wd v).Pure w) : PureAt X v w :=
  ⟨h, by
    simpa only [LocalWeil.q_eq, v.resCard_comp] using (ops _).graded h⟩

lemma derive [GoodPrimeTheorem] [WD.PureTheory] (hg : X.Geometric)
    (input : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Geometric → Y.Simple → Y.Effective →
      (Y.wd v).Pure Y.arithWeight ∧
      ∀ g : LocalWeil v.Comp, 0 < deg g → ∀ x ∈ (Y.wd v).r.roots g, IsIntegral ℤ x) :
    LocalWeight X v := by
  have pure (Y : FRep (QpBar p) (AbsGal F)) (h : Y.Geometric) (s : Y.Simple) :
      PureAt Y v Y.arithWeight := by
    apply mkPure
    obtain ⟨n,he⟩ := h.exists_effective_tate
    have h1 := (ops _).iso (h.wd_tate n v) (input _ (h.tate n) (s.twist _) he).1
    have h2 := (ops _).tate h1 (-n)
    rwa [WD.tate_tate, add_neg_cancel, WD.tate_zero,
      show ((Y.tate n).arithWeight : ℝ) + 2 * ((-n : ℤ) : ℝ) = Y.arithWeight from by
        rw [h.arithWeight_tate s.dim_pos.ne']; push_cast; ring] at h2
  have eff (Y : FRep (QpBar p) (AbsGal F)) (h : Y.Geometric) (he : Y.Effective)
      (g : LocalWeil v.Comp) (hp : 0 < deg g) :
      ∀ x ∈ (Y.wd v).r.roots g, IsIntegral ℤ x :=
    roots_all v h g _ fun _ sq h' s => (input _ h' s (he.of_subquotient h sq)).2 g hp
  have integral {a b} (r : X.HTRange a b) (g : LocalWeil v.Comp) (hp : 0 < deg g)
      (x) (hx : x ∈ (X.wd v).r.roots g) :
      IsIntegral ℤ ((v.q : QpBar p) ^ (-deg g * a) * x) ∧
      IsIntegral ℤ ((v.q : QpBar p) ^ (deg g * b) / x) := by
    constructor
    · apply eff _ (hg.tate _) (r.effective_tate hg) g hp
      rw [(hg.wd_tate (-a) v).r.roots]
      simpa only [LocalWeil.q_eq, v.resCard_comp, neg_mul, mul_neg] using
        (ops (X.wd v)).mem_tate g x (-a) hx
    · apply eff _ (hg.dual.tate _) (r.effective_dual_tate hg) g hp
      rw [(hg.dual.wd_tate b v).r.roots]
      have hi : x⁻¹ ∈ (X.dual.wd v).r.roots g := by
        rw [(hg.wd_dual v).r.roots, WD.r_dual, FRep.roots_dual]
        exact Multiset.mem_map.mpr ⟨x, hx, rfl⟩
      simpa only [LocalWeil.q_eq, v.resCard_comp, div_eq_mul_inv] using
        (ops (X.dual.wd v)).mem_tate g _ b hi

  refine ⟨pure X hg, ?_, ?_, eff X hg, integral,
    fun r g hp j x hx => integral r g hp x (((ops _).mem_iff g x).mpr ⟨j, hx⟩)⟩
  · intro w hw
    apply mkPure
    refine wd_of_simple_factors hg v (fun D => D.Pure w) ?_
      (fun _ _ _ e => e.pureFor_extension) ?_
    · intro D hd j x hx
      have mem := ((ops D).mem_iff _ x).mpr ⟨j, hx⟩
      rw [Multiset.card_eq_zero.mp ((D.r.card_roots _).trans hd)] at mem
      simp at mem
    · intro Y sq h s
      rw [← hw Y s sq]
      exact (pure Y h s).pure
  · intro g
    refine roots_all v hg g _ ?_
    intro Y sq h s x hx
    obtain ⟨w,e⟩ := (GoodPrimeTheorem.simple h s).weight_int
    obtain ⟨j,hj⟩ := ((ops _).mem_iff _ _).mp hx
    exact ⟨w - j, by simpa [e] using (pure Y h s).graded g j x hj⟩

end Assembly

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory] [Assembly.Helpers] [WD.PureTheory]
    [GoodPrimeTheorem]

theorem derive_coeffWeightMonodromy [PeriodBounds] [WD.SquareCriterion] :
    CoeffWeightMonodromy where
  atPlace hg v hv := Assembly.derive v hg fun _ h s e => coeffSimple h s e v hv

theorem derive_weightMonodromy [CoeffWeightMonodromy] [AwayTheorem] : GlobalWeightMonodromy where
  weight := globalWeight
  atPlace {F} _ _ {p} _ {X} hg v := by
    by_cases hv : v.p.val = p
    · exact CoeffWeightMonodromy.atPlace hg v hv
    exact Assembly.derive v hg fun _ h s e =>
      let a := AwayTheorem.away h s
      ⟨a.pure v hv, a.integral_wd e v hv⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
