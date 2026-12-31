module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Reading.Divisors

import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Inc.Divisor
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.BShortKernel
import OAI.NumberTheory.Langlands.HasRankExact

/-! # Zero Segre criterion

Connects the numerical conventions in the general contact-volume
result to the return formula.
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler Reading QC

variable {k : Type} [Field k] {U T : Space k}
  [HigherAPI] [ProperAPI] [GLengthExact k]

private lemma facet {d} (h : ProperDim U d) {x} (hx : x ∈ ((unit U).cycle d).support) :
    ProperDim (redPt x).space d ∧ ∃ y : (redPt x).space.Pt, Whole y d := by
  have c := (certificate_mod.components h).coeff x
  split at c
  swap
  · exact absurd c (Finsupp.mem_support_iff.mp hx)
  rename_i e
  obtain ⟨i, y, _, w⟩ := certificate_mod.point h.proper x d e
  have t : ProperDim (redPt x).space d := by
    refine ⟨w.proper, (dim_le_nat (certificate_mod.finite _ w.proper) _).mpr fun z _ => ?_⟩
    rw [mem_dimLE, ← iDim_eq_of_dimCl (dimCl_of_closedEmbedding i.pt z)]
    exact mem_dimLE.mp ((dim_le_nat (certificate_mod.finite _ h.proper) _).mp
      h.dim_le (Set.mem_univ _))
  exact ⟨t, _, w⟩

@[expose] public def Facets (U : Space k) (d : ℕ) : Prop :=
  let c := (unit U).cycle d
  ∃ t : ∀ x : c.support, ProperDim (redPt x.val).space d,
    Frame.Top (U := U) (c.support.attach.toList.map fun x =>
      ⟨_, t x, (redPt x.val).ι, c x.val⟩)

public lemma facets_mod {d} (h : ProperDim U d) : Facets U d := by
  refine ⟨fun x => (facet h x.property).1, fun a ha => ?_⟩
  rw [deg, (certificate_mod.components h).agrees ha,
    Reading.read, Finsupp.linearCombination_apply, Finsupp.sum,
    integral, List.map_map, Finset.sum_map_toList,
    LinearMap.sum_apply]
  simp [Rat.smul_def]
  symm
  rw [← Finset.sum_attach]

private lemma byComponents {d : ℕ} (h : ProperDim U d) (v : N U)
    (hyp : ∀ ⦃T : Space k⦄ (f : T ⟶ U) (ht : ProperDim T d) ⦃x : T.Pt⦄, Whole x d →
      sage ht (see f v) = 0) :
    sage h v = 0 := by
  obtain ⟨p, rfl⟩ := ink_onto v
  rw [sage_ink, deg, (certificate_mod.components h).agrees (coeff_mem p d),
    Reading.read, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨t, _, w⟩ := facet h hx
  have a := hyp (redPt x).ι t w
  rw [see_ink, sage_ink, read_turn, Polynomial.coeff_map] at a
  exact (congrArg (_ • ·) a).trans (smul_zero _)

open Inc
variable {X Y : Line U}

omit [HigherAPI] [ProperAPI] [GLengthExact k] in
private lemma regular {d : ℕ} {x : U.Pt} (h : Whole x d) (f : X.sheaf ⟶ Y.sheaf)
    (nz : x ∉ Set.range (ptMap (zeros f).ι)) :
    RegularMap X Y f := by
  have := h.proper.ftSep
  intro A _ a
  let z := point a (IsLocalRing.closedPoint A)
  obtain ⟨p, e⟩ : x ∈ Set.range (point (stalkPoint z)) := by rw [range_stalkPoint]; exact h.gen z
  have := h.red.stalk z
  have l : p.asIdeal ≤ nilradical _ := by
    rw [nilradical_eq_sInf]
    refine le_sInf fun J hj => show p ≤ ⟨J, hj⟩ from
      (p.le_iff_specializes _).mpr ((isStalk z).embedding.isInducing.specializes_iff.mp ?_)
    rw [e]
    exact h.gen _
  have : NoZeroDivisors (stalk z) := by
    refine ⟨fun {a b} e => ?_⟩
    refine ((p.2).mem_or_mem (show a*b ∈ p.1 by rw [e]; exact Ideal.zero_mem _)).imp
      (fun h => (mem_nilradical.mp (l h)).eq_zero) (fun h => (mem_nilradical.mp (l h)).eq_zero)
  obtain ⟨u⟩ := Line.Frame.nonempty X (stalkPoint z)
  obtain ⟨v⟩ := Line.Frame.nonempty Y (stalkPoint z)
  refine ⟨_, _, _, u, v, map_stalkLift z a (point_le_closed a), IsRegular.of_ne_zero fun g => ?_⟩
  have w : (zeros f).mem (stalkPoint z) :=
    fun _ => v.coeff_injective (by rw [coeff_app u v, g, zero_mul, v.coeff_zero])
  exact nz ⟨point ⟨_, w⟩ p, e⟩

/-- Vanishes wherever the homomorphism does. -/
private def Silent {Q R : QC U} (f : Q ⟶ R) (b : N U) : Prop :=
  ∀ ⦃T : Space k⦄ (i : T ⟶ U), (pull i).map f = 0 → see i b = 0

omit [HigherAPI] [ProperAPI] [GLengthExact k] in
private lemma Silent.more {Q R : QC U} {f : Q ⟶ R} {b} (h : Silent f b)
    (i : T ⟶ U) :
    Silent ((pull i).map f) (see i b) :=
  fun _ g t => by rw [← see_comp]; exact h _ t

private lemma silence_degree {d : ℕ} (h : ProperDim U d)
    {x : U.Pt} (t : Whole x d) (f : X.sheaf ⟶ Y.sheaf)
    (b : N U) (s : Silent f b) (a : N U) :
    sage h (a * (b * mark (-X.cls + Y.cls))) = 0 := by
  rw [← mul_assoc]
  cases d with
  | zero =>
    obtain ⟨p, r⟩ := ink_onto (a*b)
    rw [← r]
    exact (Says.mark _).pair_zero ..
  | succ d =>
    have q := closed_zero Y f
    have z := s (zeros f).ι (by
      ext A u v
      exact u.2 v)
    by_cases nz : x ∉ Set.range (ptMap (zeros f).ι)
    swap
    · have := q.isIso_of_reduced t.red
        (fun y => (show x ⤳ y from t.gen y).mem_closed q.pt.isClosed_range (not_not.mp nz))
      have e : b = 0 := by
        rw [← see_id b, ← IsIso.inv_hom_id (zeros f).ι, see_comp, z, map_zero]
      rw [e, mul_zero, zero_mul, map_zero]
    have g : ProperDim (zeros f).space d := by
      have p := q.finiteMap.proper.comp h.proper
      refine ⟨p, (dim_le_nat (certificate_mod.finite _ p) d).mpr fun y _ => ?_⟩
      rw [mem_dimLE, ← iDim_eq_of_dimCl (dimCl_of_closedEmbedding q.pt y)]
      have := h.proper.ftSep
      have := GLengthAPI.t0 U
      have l := iDim_lt (certificate_mod.finite _ h.proper)
        ((t.gen (ptMap _ y)).lt_of_ne fun e => nz ⟨y, e.symm⟩)
      rw [t.dim] at l
      omega
    have cut : Cut (zeros f).ι (-X.cls + Y.cls) :=
      (regular t f nz).cut inferInstance fun _ _ =>
        ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
    rw [cut.degree h g rfl, map_mul, z, mul_zero, map_zero]

private lemma silence (f : X.sheaf ⟶ Y.sheaf)
    (b : N U) (s : Silent f b) :
    b * (tint Y - tint X) = 0 := by
  rw [tint, tint, neg_sub_neg, ← neg_sub (mark _) (mark _), sub_eq_neg_add,
    ← mark_neg, ← mark_add, mul_neg, neg_eq_zero]
  refine detected fun i _ h a => byComponents h _ fun _ j g _ t => ?_
  rw [map_mul, ← see_comp, map_mul (see _), see_mark, map_add, map_neg, Pic.pull_cls, Pic.pull_cls]
  exact silence_degree g t ((pull (j ≫ i)).map f) _ (s.more _) _

variable {A B C : QC U}

/-- Numerical Euler-class support property: multiplication by e puts
one on the zeros of any map A → Y. -/
private def EulerTest (A : QC U) (Y : Line U) (e : N U) : Prop :=
  ∀ ⦃T : Space k⦄ (i : T ⟶ U)
    (f : (pull i).obj A ⟶ (Y.pull i).sheaf)
    (b : N T), Silent f b → b * see i e = 0

private lemma test_line (X Y : Line U) : EulerTest X.sheaf Y (tint Y - tint X) := by
  intro T i f b s
  rw [map_sub, see_tint, see_tint]
  exact silence f b s

omit [HigherAPI] [ProperAPI] [GLengthExact k] in
private lemma test_seq {i : A ⟶ B} {q : B ⟶ C} (h : BShort i q)
    {a c} (l : EulerTest A Y a) (r : EulerTest C Y c) :
    EulerTest B Y (a*c) := by
  intro T j f b s
  rw [map_mul, mul_comm (see _ a), ← mul_assoc]
  refine l j ((pull j).map i ≫ f) _ (fun _ k hz => ?_)
  rw [Functor.map_comp] at hz
  obtain ⟨u, e⟩ := ((h.pull j).pull k).appSEPair.exists_desc _ hz
  rw [map_mul, ← see_comp]
  refine r (k ≫ j) u _ (fun _ g z => (s.more k) g ?_)
  change (pull g).map u = 0 at z
  rw [← e, Functor.map_comp, z, Limits.comp_zero]

private lemma characteristic {p} (s : Spectrum A p) (Y : Line U) :
    EulerTest A Y (p.eval (tint Y)) := by
  induction s with
  | nil h =>
    intro T i f b z
    have hf : f = 0 := by
      ext _ x v
      have := (h.pull i x).subsingleton
      rw [Subsingleton.elim v 0, QC.Hom.app_zero, QC.Hom.app_zero]
    have := z (𝟙 _) (by rw [hf, Functor.map_zero])
    rw [see_id] at this
    rw [this, zero_mul]
  | cons q _ ih =>
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rcases q with ⟨_, _, s⟩ | ⟨_, _, s⟩
    · rw [mul_comm]
      exact test_seq s ih (test_line _ _)
    · exact test_seq s (test_line _ _) ih

private lemma projective_zero {p} (s : Spectrum A p) :
    (p.map (see (Grass.π A 1)).toRingHom).eval (-mark (ProjB.O1 A).cls) = 0 := by
  have h := characteristic (s.pull (Grass.π A 1)) (ProjB.O1 A) (𝟙 _) (Grass.q A 1) 1
  rw [see_id, one_mul] at h
  refine h (fun T i z => ?_)
  have r := (Grass.surjective_q A 1).pull i
  change (pull i).map (Grass.q A 1) = 0 at z
  rw [z] at r
  refine detected fun j _ h a => byComponents h _ fun W k v x _ => ?_
  have := v.proper.ftSep
  let t := (k ≫ j).app (stalkPoint x)
  obtain ⟨e⟩ := Line.Frame.nonempty ((ProjB.O1 A).pull i) t
  obtain ⟨_, hz⟩ := r t e.vec
  change 0 = e.vec at hz
  exact (zero_ne_one (α := stalk x) ((e.coeff_zero).symm.trans
    ((congrArg e.coeff hz).trans e.coeff_vec))).elim

omit [HigherAPI] [ProperAPI] [GLengthExact k] in
private lemma rank_b {m n : ℕ} {i : A ⟶ B} {p : B ⟶ C}
    (h : BShort i p) (l : A.HasRank m) (r : C.HasRank n) : B.HasRank (m+n) := by
  intro _ x
  obtain ⟨i, e, s⟩ := sePair_module_iff.mp (h.appSEPair x)
  exact (l x).of_exact (r x) e i s

omit [HigherAPI] [ProperAPI] [GLengthExact k] in
private lemma shape [Nontrivial (N U)] {p} (s : Spectrum A p) :
    p.Monic ∧ A.HasRank p.natDegree := by
  induction s with
  | nil h => exact ⟨Polynomial.monic_one, by simpa using h⟩
  | cons q _ ih =>
    rename_i _ L _ _ _
    have m := Polynomial.monic_X_sub_C (tint L)
    refine ⟨m.mul ih.1, ?_⟩
    rw [m.natDegree_mul ih.1, Polynomial.natDegree_X_sub_C]
    rcases q with ⟨_, _, h⟩|⟨_, _, h⟩
    · rw [add_comm]
      exact rank_b h ih.2 L.isLine
    · exact rank_b h L.isLine ih.2

/-- High coefficients tautologically integrate correctly. -/
private lemma high {d n : ℕ} (h : ProperDim U d) (r : A.HasRank n)
    {p} (s : Spectrum A p) (a : N U) {j} (hj : n ≤ j) :
    sage h (a * ((p - Polynomial.X ^ n).coeff j)) = 0 := by
  cases subsingleton_or_nontrivial (N U)
  · rw [Subsingleton.elim a 0, zero_mul, map_zero]
  refine byComponents h _ (fun T i g x _ => ?_)
  obtain ⟨mon, k⟩ := shape s
  have := g.proper.ftSep
  have xn := (r (i.app (stalkPoint x))).unique (k _)
  subst n
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  rcases hj.eq_or_lt with rfl|lt
  · rw [ite_eq_left rfl, mon.coeff_natDegree, sub_self, mul_zero, map_zero, map_zero]
  · rw [ite_eq_right lt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt lt, sub_self, mul_zero,
      map_zero, map_zero]

open Polynomial in
omit [HigherAPI] [ProperAPI] in
private lemma select {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    {f : R →ₐ[ℝ] S} {g : R →ₗ[ℝ] ℝ} {g' : S →ₗ[ℝ] ℝ} {H : S} {m : ℕ}
    (moment : ∀ a (n : ℕ), g' (f a * H^n) = if n = m then g a else 0)
    (a : R) (p : Polynomial R) :
    g' (f a * (p.map f.toRingHom).eval (-H)) = (-1)^m * g (a * p.coeff m) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, eval_add, coeff_add, mul_add, mul_add, _root_.map_add, hp, hq,
      _root_.map_add, mul_add]
  | monomial n x =>
    rw [map_monomial, eval_monomial, coeff_monomial, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, ← mul_assoc, ← _root_.map_mul,
      show -H = (-1 : ℝ) • H by rw [neg_one_smul],
      smul_pow, mul_smul_comm, map_smul, moment, smul_eq_mul]
    by_cases e : n=m
    · subst m; simp
    · simp [e]

/-- All positive Segre numbers vanish, universally on proper integral tests,
with arbitrary further divisor factors.
Here `m` is rank minus one, `Q` is the dual bundle. `score` is ordinary
degree in the indicated dimension of a polynomial in line classes. -/
@[expose] public def SegreZero (Q : QC U) (m : ℕ) : Prop :=
  ∀ ⦃T : Space k⦄ (i : T ⟶ U) (d : ℕ), ProperDim T d →
    ∀ ⦃x : T.Pt⦄, Whole x d →
    let B := (pull i).obj Q
    ∀ n, m < n → ∀ p : Paper T, score (d+m)
      (turn (Grass.π B 1) p * (.X (ProjB.O1 B).cls : Paper _) ^ n) = 0

variable [Grass.API] [PBPushAPI]

private lemma fromWhole {m : ℕ} (r : A.HasRank (m+1)) (z : SegreZero A m)
    (i : T ⟶ U) {d} (g : ProperDim T d) {x : T.Pt} (t : Whole x d)
    {p} (s : Spectrum ((pull i).obj A) p) (j) (a) :
    sage g (a * ((p - Polynomial.X ^ (m+1)).coeff j)) = 0 := by
  have R := r.pull i
  by_cases h : m < j
  · exact high g R s a h
  let B := (pull i).obj A
  have sel (a : N T) (n : ℕ) :
      sage (g.proj R) (see (Grass.π B 1) a * mark (ProjB.O1 B).cls ^ n) =
        if n = m then sage g a else 0 := by
    rcases lt_or_ge m n with l|l
    · rw [ite_eq_right l.ne']
      obtain ⟨b, rfl⟩ := ink_onto a
      rw [see_ink, mark, ← map_pow, ← map_mul, sage_ink]
      exact z i d g t n l b
    · have := sage_proj g (g.proj R) R rfl (.id_horiz _) a
        (Nat.lt_succ_of_le l)
      rw [see_id] at this
      exact this
  have e := select sel a (p * Polynomial.X^(m-j))
  rw [Polynomial.map_mul, Polynomial.eval_mul, projective_zero s,
    zero_mul, mul_zero, map_zero, Polynomial.coeff_mul_X_pow', ite_eq_left (by omega),
    show m-(m-j) = j by omega] at e
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right (by omega), sub_zero]
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

public lemma from_segre {m : ℕ} (r : A.HasRank (m+1)) (z : SegreZero A m) :
    Blank A (m+1) := by
  intro T i d g p s j a
  refine byComponents g _ fun _ f h _ t => ?_
  have := fromWhole r z (f ≫ i) h t (s.pull f) j (see f a)
  rw [← Polynomial.map_X (f := (see f).toRingHom), ← Polynomial.map_pow,
    ← Polynomial.map_sub, Polynomial.coeff_map] at this
  rw [map_mul]
  exact this

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
