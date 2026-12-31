module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World.Polygon
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Foundation
public import OAI.NumberTheory.Langlands.PolygonStatement
import OAI.NumberTheory.Langlands.FinPlace.LabelFiber
import OAI.NumberTheory.Langlands.PadicValuation
import OAI.NumberTheory.Langlands.PComparison
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.Extensions.Multiset.Spread
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Rephrase Theorem C for the charter

We move labels via composition throughout. Extend the necessary
comparisons on algebraic numbers to comparisons on whole coefficient
fields when computing slopes or exponents.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

open Extensions

open World FRep WeilDegree Function
open scoped BigOperators
set_option autoImplicit false

section

variable {s t : Multiset ℝ} {n k : ℕ}

private lemma entry_eq : entry s = s.orderStat := rfl

private lemma height_eq {L : ℕ → ℝ}
    (h : ∀ i < s.card, L i = s.orderStat i) (hk : k ≤ s.card) :
    height L k = s.lowSum k := by
  rw [Multiset.lowSum_eq hk]
  exact Finset.sum_congr rfl fun i hi => h i ((Finset.mem_range.mp hi).trans_le hk)

private lemma major (hm : s.MajorizedBy t) (ht : t.card = n) {L H : ℕ → ℝ}
    (hL : ∀ i < s.card, L i = s.orderStat i) (hH : ∀ i < t.card, H i = t.orderStat i) :
    Majorized n L H := by
  subst n
  have e := hm.card_eq.ge
  constructor
  · intro k hk
    rw [height_eq hH hk, height_eq hL (hk.trans e)]
    exact hm.low k
  rw [height_eq hH le_rfl, height_eq hL e, Multiset.lowSum_of_ge le_rfl,
    Multiset.lowSum_of_ge hm.card_eq.le, hm.sum_eq]

private lemma major' (hm : s.MajorizedBy t) (ht : t.card = n) :
    Majorized n s.orderStat t.orderStat :=
  major hm ht (fun _ _ => rfl) (fun _ _ => rfl)

private lemma spread' (hs : s.card = n) :
    ∀ i < s.spread.card, spread n s.orderStat i = s.spread.orderStat i := by
  subst n
  rw [Multiset.card_spread]
  exact fun _ hi => (Multiset.orderStat_spread hi).symm

private lemma contacts (hs : s.card = n) (ht : t.card = n) :
    Contacts n s.orderStat t.orderStat =
      {k | k ≤ n ∧ s.HasBreak k ∧ s.lowSum k = t.lowSum k} := by
  ext k
  refine and_congr_right fun hk => and_congr ?_ ?_
  · rw [Multiset.HasBreak, hs]
    grind
  · rw [height_eq (fun _ _ => rfl) (hk.trans_eq ht.symm),
      height_eq (fun _ _ => rfl) (hk.trans_eq hs.symm), eq_comm]

private lemma cut (hs : s.card = n) (hk : k ≤ n) (hb : s.HasBreak k) {x}
    (hx : x ∈ s) :
    x ∈ s.lastN (n-k) ↔ k = 0 ∨ s.orderStat (k-1) < x := by
  subst n
  rcases k with _|k
  · rw [Nat.sub_zero, Multiset.lastN_of_ge le_rfl]; simp [hx]
  · rw [hb.lastN_eq_filter (by omega) hk]; simp [hx]

end

private lemma mean {I J : Type} {s : Finset J} (e : I ≃ s) (f : J → Multiset ℝ) (n : ℕ)
    (h : ∀ j, (f j).card = n) (i : ℕ) :
    (Multiset.orderMean n s f).orderStat i =
    (∑ᶠ x, entry (f (e x)) i) / Nat.card I := by
  classical
  let := Fintype.ofEquiv _ e.symm
  simp_rw [entry_eq]
  rw [Multiset.orderStat_orderMean (fun a _ => h a), Finset.expect_eq_sum_div_card,
    Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    finsum_eq_sum_of_fintype, ← Finset.sum_attach,
    Finset.attach_eq_univ, ← Equiv.sum_comp e]

open Module Module.End

private lemma eig {k W : Type} [Field k] [Group W] (Y : FRep k W)
    (g : W) (P Q : k → Prop)
    (h : ∀ x ∈ Y.roots g, P x ↔ Q x) :
    (⨆ x, ⨆ (_ : P x), maxGenEigenspace (Y.ρ g) x) =
      ⨆ x, ⨆ (_ : Q x), maxGenEigenspace (Y.ρ g) x := by
  refine iSup_congr fun x => ?_
  by_cases e : maxGenEigenspace (Y.ρ g) x = ⊥
  · simp [e]
  rw [h]
  rw [roots, charpoly, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← hasEigenvalue_iff_isRoot_charpoly]
  exact HasUnifEigenvalue.lt (k := ⊤) zero_lt_one e

local instance : Countable Qbar := by
  have h := Algebraic.countable ℚ Qbar
  have e : {x : Qbar | IsAlgebraic ℚ x} = Set.univ := Set.eq_univ_of_forall (fun x => Algebra.IsAlgebraic.isAlgebraic x)
  rw [e,Set.countable_univ_iff] at h
  exact h

variable {p : ℕ} [Fact p.Prime]

open IntermediateField in
private lemma range (ι : Qbar →+* QpBar p) (x : QpBar p) (hx : IsAlgebraic ℚ x) :
    x ∈ Set.range ι := by
  let := ι.toAlgebra
  have h : IsIntegral Qbar x := hx.isIntegral.tower_top
  have := adjoin.finiteDimensional h
  exact mem_bot.mp ((eq_bot_of_isAlgClosed_of_isAlgebraic Qbar⟮x⟯) ▸ mem_adjoin_simple_self Qbar x)

private lemma embed (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    Nonempty (Qbar →+* K) :=
  ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] K).toRingHom⟩

variable {F : Type} [Field F] [NumberField F]

private lemma exists_normalized (v : FinPlace F) : ∃ P, Normalized v P := by
  let : Fact v.p.val.Prime := ⟨v.p.property⟩
  obtain ⟨ι⟩ := embed (QpBar v.p.val)
  refine ⟨(IsAbsoluteValue.toAbsoluteValue norm).comp ι.injective, fun x => ?_⟩
  change ‖ι x‖ = _
  rw [map_ratCast, ← map_ratCast (algebraMap ℚ_[v.p.val] _), norm_algebraMap'']

variable [PeriodRings] [LocalWDData]

/-- Headline input with reference lift, embedding and resulting bounds. -/
private structure Input (X : GaloisRep p F) (v : FinPlace F) where
  g : LocalWeil v.Comp
  deg_g : deg g = 1
  i : QpBar p →+* ℂ
  ht (τ) : (X.ht τ).card = X.dim
  bounds (g) : deg g = 1 → HodgeBounds X v g i

variable {X : GaloisRep p F} {v : FinPlace F} (a : Input X v)

namespace Input

open Analysis.Langlands

include a

private lemma refBounds : HodgeBounds X v a.g a.i := a.bounds _ a.deg_g

private def expoList := X.wdExponents v a.g a.i

omit a in
private def gradeList (X : GaloisRep p F) (v : FinPlace F) : Multiset ℝ :=
  (X.wd v).grades.map Int.cast

private lemma count {g} (hg : deg g = 1) :
    ((X.wd v).r.roots g).card = X.dim := by
  simpa only [wdExponents,Multiset.card_map,meanHT,Multiset.card_orderMean] using
    (a.bounds g hg).complex.card_eq

private lemma roots {g} (hg : deg g = 1) :
    ((X.wd v).r.roots g).card = X.dim ∧
      ∀ x ∈ (X.wd v).r.roots g, x ≠ 0 ∧ ∀ ι : Qbar →+* QpBar p, x ∈ Set.range ι :=
  ⟨a.count hg, fun x hx =>
    ⟨by rintro rfl; exact FRep.zero_notMem_roots _ _ hx,
     fun ι => range ι x ((a.bounds g hg).roots x hx)⟩⟩

private lemma card : a.expoList.card = X.dim :=
  (Multiset.card_map _ _).trans (a.count a.deg_g)

private lemma slopes (ι : Qbar →+* QpBar p) (P : AbsoluteValue Qbar ℝ)
    (hp : Normalized v P) :
    (library p F).SlopeBounds X v ι P (gradeList X v).orderStat := by
  let : Fact v.p.val.Prime := ⟨v.p.property⟩
  have : @Algebra.IsAlgebraic ℚ Qbar _ _ DivisionRing.toRatAlgebra := by
    rw [show DivisionRing.toRatAlgebra (R := Qbar) = (inferInstance : Algebra ℚ Qbar) from Subsingleton.elim ..]
    infer_instance
  obtain ⟨j,hj⟩ := exists_padic_embedding_of_absoluteValue P hp
  obtain ⟨r,hr⟩ := exists_padic_comparison ι j
  let q := r.toRingHom
  have n x : ‖q (ι x)‖ = P x := (congrArg norm (hr x)).trans (hj x)
  have w τ : τ ∈ (library p F).fiber v P ↔ embComp F ι τ ∈ v.labelFiber q := by
    rw [FinPlace.mem_labelFiber]
    change (∀ x, _ = ‖algebraMap _ v.Comp x‖) ↔ ∀ x, ‖q (ι _)‖ = _
    simp only [Place.norm_algebraMap,n]
  let e : (library p F).fiber v P ≃ v.labelFiber q :=
    (embComp F ι).subtypeEquiv w
  have m : (library p F).localMean X v ι P = (X.fiberHT v q).orderStat := by
    funext i
    exact (mean e (fun τ => (X.ht τ).map Int.cast) _ (by simp [a.ht]) _).symm
  constructor
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_pos.mpr (v.labelFiber_nonempty q rfl)
  have b := a.refBounds.slopes rfl q
  rw [m]
  have c : (X.fiberHT v q).card = X.dim := Multiset.card_orderMean
  have d := b.slopes.card_eq.trans c
  refine ⟨(X.wdSlopes v a.g q).orderStat, ?_, major' b.slopes c,
    major b.mono (by rw [Multiset.card_spread,d]) (fun _ _ => rfl) (spread' d),
    major b.spread (by rw [Multiset.card_spread,c]) (spread' d) (spread' c)⟩
  intro g hg i _
  rw [b.indep g hg, entry_eq]
  refine congrArg (fun s => Multiset.orderStat s i) (Multiset.map_congr rfl fun x hx => ?_)
  have t := n (invFun ι x)
  rw [invFun_eq ((a.roots hg).2 x hx |>.2 ι)] at t
  rw [padSlope,World.slope,t]

private lemma grade_card : (X.wd v).grades.card = X.dim := by
  let : Fact v.p.val.Prime := ⟨v.p.property⟩
  obtain ⟨r⟩ := exists_padic_equiv p v.p.val
  have b := a.refBounds.slopes rfl r.toRingHom
  simpa only [Multiset.card_map,Multiset.card_spread,wdSlopes,a.count a.deg_g] using b.mono.card_eq

private lemma grade {i} (hi : i < X.dim) :
    ∃ j : ℤ, (gradeList X v).orderStat i = j ∧
      IsLeast {k | i < finrank (QpBar p) ((X.wd v).fil k)} j := by
  simp only [← a.refBounds.grades, ← Multiset.orderStat_le_iff
    (hi.trans_eq a.grade_card.symm)]
  exact ⟨_,Multiset.orderStat_map _ (by intro x y h; exact_mod_cast h)
    (hi.trans_eq a.grade_card.symm), le_refl ((X.wd v).grades.orderStat i), fun _ h => h⟩

private lemma mean_eq (ι : Qbar →+* QpBar p) (i : ℕ) :
    X.meanHT.orderStat i =
      (∑ᶠ τ, (library p F).Hentry X ι τ i) / finrank ℚ F := by
  let e := (embComp F ι).trans (Equiv.subtypeUnivEquiv (Finset.mem_univ ·)).symm
  rw [← NumberField.Embeddings.card F Qbar, ← Nat.card_eq_fintype_card]
  exact mean e _ _ (by simp [a.ht]) _

private abbrev cuts :=
  Contacts X.dim a.expoList.orderStat X.meanHT.orderStat

private lemma cuts_eq :
    a.cuts = X.contacts v a.g a.i :=
  contacts a.card Multiset.card_orderMean

private lemma reads (ι : Qbar →+* QpBar p) (γ : Qbar →+* ℂ)
    (g : LocalWeil v.Comp) (hg : deg g = 1) :
    a.expoList = ((X.wd v).r.roots g).map (expo v ι γ) ∧
      ∀ k ∈ a.cuts, X.wdUpper v a.g a.i k =
        (library p F).upper X v ι γ g a.expoList.orderStat k := by
  obtain ⟨r,hr⟩ := exists_padic_complex_comparison ι γ
  obtain ⟨len,up⟩ := a.refBounds.indep g hg r.toRingHom
  have h x (hx : x ∈ (X.wd v).r.roots g) :
      complexExp v.q r.toRingHom x = expo v ι γ x := by
    rw [complexExp, expo, ← hr, invFun_eq (((a.roots hg).2 x hx).2 ι)]
    rfl
  refine ⟨len.trans (Multiset.map_congr rfl h), fun k hk => (up k).trans ?_⟩
  rw [a.cuts_eq] at hk
  refine eig (X.wd v).r g _ _ (fun x hx => ?_)
  refine Iff.trans ?_ (and_iff_right hx).symm
  rw [← len, ← h x hx]
  refine cut a.card hk.1 hk.2.1 ?_
  rw [expoList,len]
  exact Multiset.mem_map_of_mem _ hx

omit a in
private lemma factors {w : ℚ} (hw : (library p F).OneWeight X w) : X.FactorsArith w :=
  fun Y hs hy => (weight _).symm.trans (hw Y hs hy)

private lemma chart :
    Nonempty ((library p F).Chart X v) := by
  let e : a.cuts ≃ X.contacts v a.g a.i := Set.equivOfEq a.cuts_eq
  obtain ⟨c⟩ := a.refBounds.contact
  have t k := (c.range (e k) _).mpr rfl
  exact ⟨{
    H := X.meanHT.orderStat
    L := a.expoList.orderStat
    G := (gradeList X v).orderStat
    roots := fun _ => a.roots
    mean := fun ι i _ => a.mean_eq ι i
    complex := fun ι γ g hg i _ => congrArg (fun s => Multiset.orderStat s i) (a.reads ι γ g hg).1
    grades := fun _ => a.grade
    slopes := a.slopes
    bound := major' a.refBounds.complex Multiset.card_orderMean
    step := fun k => c.step (e k)
    flag := fun {i j} h => c.anti (show e i ≤ e j from h)
    dim := fun k => c.dim (e k)
    canonical := fun ι γ g hg k T => by
      rw [← (a.reads ι γ g hg).2 k k.prop]
      exact (c.range (e k) T).symm
    pure := fun hw k => by
      obtain ⟨j,r,_⟩ := a.refBounds.pure (factors hw) (e k)
      exact ⟨j,(t k).trans r⟩
    covers := fun hw he j => by
      have u : a.expoList = X.meanHT :=
        Multiset.ext_orderStat (a.card.trans Multiset.card_orderMean.symm)
          (fun i h => he i (by rwa [← a.card]))
      obtain ⟨k,r⟩ := a.refBounds.covers (factors hw) u j
      obtain ⟨k,rfl⟩ := e.surjective k
      exact ⟨k,(t k).trans r⟩
  }⟩

end Input

public theorem hodge [GeoAPI] [HodgeAPI] :
    (library p F).HodgeBounds where
  embeddings := ⟨embed _,embed _⟩
  labels := embComp_bijective F
  valuation := exists_normalized
  charts {X} hx _ v := by
    obtain ⟨i⟩ := exists_padic_complex_equiv p
    have h := (geometric X).mp hx
    exact Input.chart ⟨_,deg_frob _,i.toRingHom,h.ht_card, fun _ g => HodgeAPI.bounds h v _ g _⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
