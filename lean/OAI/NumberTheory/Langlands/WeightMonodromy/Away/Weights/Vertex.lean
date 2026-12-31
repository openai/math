module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Attainment
public import OAI.NumberTheory.Langlands.FRep.Exceptional
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.NumberInput
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Propagation
import OAI.NumberTheory.Langlands.FRep.FRepExact
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.UnitWonder
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-!
# Propagating exact slopes
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open Langlands Langlands.Extensions

set_option autoImplicit false

open _root_.Filter

variable {p : ℕ} [Fact p.Prime]
    {X Y : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

open Langlands.FRep Propagation

def test (X : FRep (QpBar p) (AbsGal ℚ)) (f : Fraction β) :
    ℕ → FRep (QpBar p) (AbsGal ℚ)
  | 0 => tateLine ℚ p (-f.n)
  | k+1 => X.tensor (test X f k)

lemma test_continuous (h : X.IsContinuous) (f : Fraction β) (k : ℕ) : (test X f k).IsContinuous := by
  induction k with
  | zero => exact isContinuous_tateLine ℚ p (-f.n)
  | succ k ih => exact h.tensor ih

lemma test_root (f : Fraction β) (g : AbsGal ℚ) {s : Multiset (QpBar p)}
    (h : ∀ x ∈ s, x ∈ X.roots g) :
    s.prod * cycloPow ℚ p (-f.n) g ∈ (test X f s.card).roots g := by
  induction s using Multiset.induction with
  | empty => simp [test,tateLine]
  | cons x s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    rw [Multiset.prod_cons, mul_assoc, Multiset.card_cons, test, roots_tensor, Multiset.mem_tensor]
    exact ⟨x,h.1,_,ih h.2,rfl⟩

lemma closed_one (h : X.IsContinuous) : IsClosed {g | 1 ∈ X.roots g} := by
  let b := Module.finBasis (QpBar p) X
  convert isClosed_eq ((continuous_const (y := 1)).sub (h.matrix b)).matrix_det
    (continuous_const (y := 0)) using 1
  ext g
  rw [Set.mem_ofPred, roots, Polynomial.mem_roots (X.charpoly_monic g).ne_zero,
    Polynomial.IsRoot, charpoly, LinearMap.eval_charpoly, map_one,
    ← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_one]
  rfl

/-- 1 is a tensor eigenvalue on a nonempty open set. -/
def Patch (Y Z : FRep (QpBar p) (AbsGal ℚ)) : Prop :=
  ∃ U : Set (AbsGal ℚ), IsOpen U ∧ U.Nonempty ∧ ∀ g ∈ U, 1 ∈ (Y.tensor Z).roots g

variable {Z : FRep (QpBar p) (AbsGal ℚ)}

open Set in
lemma Patch.cover (h : Patch Y Z) :
    ∃ s : Finset (AbsGal ℚ), ∀ g, ∃ c ∈ s, 1 ∈ (Y.tensor Z).roots (g*c) := by
  obtain ⟨U,ho,⟨x,hx⟩,ok⟩ := h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun c => (· * c) ⁻¹' U)
    (fun _ => ho.preimage (continuous_id.mul continuous_const))
    (fun g _ => mem_iUnion.mpr ⟨g⁻¹ * x, by simpa⟩)
  refine ⟨s,fun g => ?_⟩
  obtain ⟨c,hc,hu⟩ := mem_iUnion₂.mp (hs (mem_univ g))
  exact ⟨c,hc,ok _ hu⟩

lemma localize (hz : Z.IsContinuous) (hy : Y.IsContinuous) (patch : Patch Y Z) :
    ∃ A : FRep _ _, A.IsSubquotient Y ∧ A.Simple ∧ Patch A Z := by
  induction Y using FRep.ses_induction with
  | zero Y hd =>
    obtain ⟨U,_,⟨g,hg⟩,ok⟩ := patch
    have pos := Multiset.card_pos_iff_exists_mem.mpr ⟨_,ok g hg⟩
    simp [hd] at pos
  | step A Y B ses sim ih =>
    obtain ⟨U,ho,ne,ok⟩ := patch
    have left := ses.isSubquotient_left
    by_cases h : ∀ g ∈ U, 1 ∈ (A.tensor Z).roots g
    · exact ⟨A,left,sim,U,ho,ne,h⟩
    push Not at h
    obtain ⟨g,hg,bad⟩ := h
    have cl := closed_one ((hy.of_subquotient left).tensor hz)
    have inB : Patch B Z := by
      refine ⟨_,ho.inter cl.isOpen_compl,⟨g,hg,bad⟩,?_⟩
      rintro x ⟨hx,no⟩
      have := ok x hx
      rw [(ses.rTensor Z).roots, Multiset.mem_add] at this
      exact this.resolve_left no
    have right := ses.isSubquotient_right
    obtain ⟨P,sub,more⟩ := ih (hy.of_subquotient right) inB
    exact ⟨P,sub.trans right,more⟩

lemma incl (h : Y.IsSubquotient X) (g) : Y.roots g ⊆ X.roots g := by
  obtain ⟨_,_,_,l,r⟩ := h.exists_ses
  rw [l.roots,r.roots]
  exact fun _ mem => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr mem)))

@[expose] public def Spark (Y : FRep (QpBar p) (AbsGal ℚ)) (β : ℝ) (v : FinPlace ℚ) : Prop :=
  ∃ x ∈ Y.aFrobRoots v, HasAllNorm x ((v.q : ℝ)^β)

lemma resolve [WeightCyclo] [PNT.FrobeniusDensity]
    (num : NumberInput) (att : Attainment)
    (h : Extremal X ι E β) (hb : 0 < β) (sub : Y.IsSubquotient X)
    (lit : ∀ᶠ v in cofinite, Spark Y β v) :
    ∃ f : Fraction β, Patch Y (test X f (f.d - 1)) := by
  obtain ⟨f,U,ho,ne,hits⟩ := gather num att h hb
  refine ⟨f,U,ho,ne,fun g hg => ?_⟩
  by_contra fail
  have hp : ∀ᶠ v : FinPlace ℚ in cofinite, v.p.val ≠ p := by
    simpa using FinPlace.tendsto_q_cofinite (F := ℚ) |>.eventually (eventually_ne_atTop p)
  have cl := closed_one ((h.isContinuous.of_subquotient sub).tensor
    (test_continuous h.isContinuous f (f.d - 1)))
  obtain ⟨_,⟨hv,hf⟩,v,⟨hit,pne,x,hx,norm⟩,z,rfl⟩ := dense_iff_inter_open.mp
    (PNT.FrobeniusDensity.dense_arithmetic (hits.and (hp.and lit)).degreeOne) _
    (ho.inter cl.isOpen_compl)
    ⟨g,hg,fail⟩
  obtain ⟨s,xs,mem,card,prod⟩ := hit z hv x (incl sub _ hx) norm
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem xs
  apply hf
  change 1 ∈ (Y.tensor (test X f (f.d - 1))).roots _
  rw [roots_conj, roots_tensor, Multiset.mem_tensor, ← card, Multiset.card_cons, Nat.add_sub_cancel]
  refine ⟨x,hx,_,test_root f v.aFrob (fun y hy => mem y (Multiset.mem_cons.mpr (.inr hy))),?_⟩
  rw [Multiset.prod_cons] at prod
  rw [← mul_assoc, prod, WeightCyclo.frob _ pne, zpow_neg, zpow_natCast,
    mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast v.q_pos.ne'))]

variable (law : TensorLaw (QpBar p) (AbsGal ℚ)) (h : Extremal X ι E β)

include law h

lemma vertex {f : Fraction β} (sub : Y.IsSubquotient X) (sim : Y.Simple)
    (patch : Patch Y (test X f (f.d - 1)))
    (g : AbsGal ℚ) (q : ℕ) (qp : 0 < q)
    (cy : ∀ w, cycloPow ℚ p w g = q ^ w)
    (up : ∀ x ∈ X.roots g, AllNormLe x ((q : ℝ)^β)) :
    ∀ x ∈ Y.roots g, HasAllNorm x ((q : ℝ)^β) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero f.pos.ne'
  rw [hk, Nat.succ_sub_one] at patch
  obtain ⟨s,cover⟩ := patch.cover
  let r := (q : ℝ)^β
  have rp : 0 < r := by positivity
  have hx : Band g r X := ⟨h.semisimple,up⟩
  have hz (d : ℕ) : Band g (r^d * ((q : ℝ)^f.n)⁻¹) (test X f d) := by
    induction d with
    | zero =>
      rw [pow_zero, one_mul, test, tateLine]
      refine ⟨(simple_line _).semisimple, ?_⟩
      intro x
      rw [roots_line, cy, zpow_neg, zpow_natCast, Multiset.mem_singleton]
      rintro rfl
      exact ((hasAllNorm_natCast _).pow _).inv.le
    | succ d ih =>
      rw [pow_succ', mul_assoc, test]
      exact hx.tensor law ih
  refine propagate law sim rp (fun x hx => up x (incl sub _ hx)) ?_ cover

  have ht := hz k
  have eq : r ^ f.d = (q : ℝ)^f.n := f.clear (by positivity)
  rwa [← eq, hk, pow_succ', mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ rp.ne'), one_mul] at ht

@[expose] public def OnFace (X Y : FRep (QpBar p) (AbsGal ℚ)) (β : ℝ) : Prop :=
  ∀ v : FinPlace ℚ, X.BigGood v →
    ∀ x ∈ Y.aFrobRoots v, HasAllNorm x ((v.q : ℝ)^β)

/-- Propagation using primes with complex-conjugation Frobenius concentrates at least one simple constituent of
the sparking part on the extremal face. -/
public theorem vertex_piece [WeightCyclo] [PNT.FrobeniusDensity]
    (num : NumberInput) (att : Attainment) (hb : 0 < β)
    (sub : Y.IsSubquotient X) (lit : ∀ᶠ v in cofinite, Spark Y β v) :
    ¬ X.BigGoodPrime p ∧ ∃ Z : FRep _ _, Z.IsSubquotient Y ∧ Z.Simple ∧ OnFace X Z β := by
  obtain ⟨f,patch⟩ := resolve num att h hb sub lit
  obtain ⟨Z,zy,sim,part⟩ := localize (test_continuous h.isContinuous _ _)
    (h.isContinuous.of_subquotient sub) patch
  have zx := zy.trans sub
  have ok := vertex law h zx sim part
  have bad : ¬ X.BigGoodPrime p := by
    intro good
    obtain ⟨g,hg,n,hn,cy⟩ := WeightCyclo.inertia good
    have roots : X.roots g = Multiset.replicate X.dim 1 := by
      rw [← roots_one_group, FRep.roots, charpoly, hg, FRep.roots, charpoly, map_one]
    have gt : 1 < (n : ℝ)^β := Real.one_lt_rpow (by exact_mod_cast hn) hb
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem (s := Z.roots g) |>.mp
      (by rw [card_roots]; exact sim.dim_pos)
    have eq : ∀ y ∈ X.roots g, y = 1 := by
      rw [roots]
      exact fun _ hy => (Multiset.mem_replicate.mp hy).2
    obtain rfl := eq x (incl zx _ hx)
    refine gt.ne (hasAllNorm_one.unique (ok g n (by omega) cy ?_ 1 hx))
    intro y hy
    rw [eq y hy]
    exact hasAllNorm_one.le.mono gt.le
  refine ⟨bad,Z,zy,sim,fun v hv => ok v.aFrob v.q v.q_pos (fun w => ?_) (h.bound v hv)⟩
  exact WeightCyclo.frob w (fun e => bad (by subst p; exact hv))

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
