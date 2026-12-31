module

public import OAI.NumberTheory.Langlands.PolygonStatement
public import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.InvariantLift.Invariant
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.ExteriorAPI
public import OAI.ArithmeticGeometry.Langlands.LocalAvatar.LocalAPI
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.ArithmeticGeometry.Langlands.PEmbeddingAlg

import OAI.ArithmeticGeometry.Langlands.AvatarLocal.Prescription
import OAI.NumberTheory.Langlands.FinPlace.LabelFiber
import OAI.NumberTheory.Langlands.MultivectorAnnihilator
import OAI.NumberTheory.Langlands.FRep.ExteriorBasic
import OAI.NumberTheory.Langlands.ExteriorSpectra
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Exterior
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.LocalBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.Operations
import OAI.NumberTheory.Langlands.Extensions.Multiset.Sums
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Spectral
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.WD.Endpoints

/-!
# The contact flag

The construction uses the numerical contact (paired) at the coefficient valuation.
In the away case, it needs only that Frobenius roots are p-units.
-/

open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands.Extensions

set_option autoImplicit false

/-!
## Lifting a spectral line to a local Galois subrepresentation

Prescribe the line's labels to be largest; the required numerical balance
will come from the polygon contact lemma.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open Function WeilDegree

section

variable {k G : Type} [Field k] [Group G]

private lemma embeds (Y X : FRep k G) (hd : Y.dim = 1)
    (h : ∃ v : Y.linHom X, v ≠ 0 ∧ ∀ g, (Y.linHom X).ρ g v = v) :
    Y.Embeds X := by
  obtain ⟨v, hv, hv'⟩ := h
  let f : Y.Hom X := FRep.Hom.mk' _ _ (Y.linEval X v) fun g x ↦
    by simpa only [hv'] using Y.linEval_ρ X v g x
  refine ⟨f, (FRep.simple_of_dim_one hd).injective fun e ↦ ?_⟩
  exact hv (congrArg (·.toLinearMap) e)


private lemma scalar (Y : FRep k G) (hd : Y.dim = 1) (g : G) (x : Y) :
    Y.ρ g x = Y.char g • x := by
  have h : Module.finrank k Y = 1 := hd
  rw [FRep.char, FRep.ρ_of_dim_one hd, map_smul, LinearMap.trace_id, h, Nat.cast_one,
    smul_eq_mul, mul_one]
  rfl

variable [CharZero k] [TopologicalSpace G] [WeilDegree G]

private def HasFixed (D : WD k G) : Prop :=
  ∃ v : D, v ≠ 0 ∧ D.N v = 0 ∧ ∀ g, D.r.ρ g v = v

private lemma fixed_of_iso {D D' : WD k G} (h : D.Iso D') : HasFixed D' → HasFixed D := by
  rintro ⟨v, hv, hn, he⟩
  obtain ⟨f⟩ := h.symm
  exact ⟨f v, fun h ↦ hv (f.injective (h.trans (map_zero f).symm)),
    by rw [← f.map_N, hn, map_zero],
    fun g ↦ by rw [← f.intertwine, he]⟩

private lemma fixedHom (Y X : WD k G) (hd : Y.r.dim = 1)
    (v : X) (hv : v ≠ 0) (hn : X.N v = 0) (he : ∀ g, X.r.ρ g v = Y.r.char g • v) :
    HasFixed (Y.linHom X) := by
  have nz : Y.N = 0 := by simpa only [hd, pow_one] using Y.N_pow_dim
  let a : Y ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; exact hd)
  let f : Y →ₗ[k] X := a.toLinearMap.smulRight v

  have ef (x : Y) : f x = a x • v := rfl
  refine ⟨f, ?_, ?_, fun g ↦ ?_⟩
  · intro h
    apply hv
    have h' : f = 0 := h
    have h1 := ef (a.symm 1)
    rw [h', LinearMap.zero_apply, a.apply_symm_apply, one_smul] at h1
    exact h1.symm
  · change X.N ∘ₗ f - f ∘ₗ Y.N = 0
    rw [nz, LinearMap.comp_zero, sub_zero]
    exact LinearMap.ext fun x ↦ show X.N (f x) = 0 by rw [ef, map_smul, hn, smul_zero]
  · have comm (x) : X.r.ρ g (f x) = f (Y.r.ρ g x) := by
      rw [scalar _ hd, map_smul, ef, map_smul, he, smul_comm]
    change X.r.ρ g ∘ₗ f ∘ₗ Y.r.ρ g⁻¹ = f
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comm, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]

end


variable [PeriodRings] [LocalWDData]
  [LocalWDTheory] [GeoAPI] [InvariantLift]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]
  {Y X : FRep (QpBar p) (AbsGal K)}

private lemma embedLine (hx : X.LocalGeometric) (hy : Y.LocalGeometric) (hd : Y.dim = 1)
    {a : PEmbedding p K → ℤ} (hy' : ∀ τ, Y.localHT τ = {a τ})
    (ht : ∀ τ b, b ∈ X.localHT τ → b ≤ a τ)
    {v : X.localWD} (hv : v ≠ 0) (hn : X.localWD.N v = 0)
    (he : ∀ g, X.localWD.r.ρ g v = Y.localWD.r.char g • v) :
    Y.Embeds X := by
  apply embeds Y X hd
  refine InvariantLift.lift (hy.linHom hx) ?_ (fixed_of_iso (hy.localWD_linHom hx)
    (fixedHom _ _ (hy.localWD_dim.trans hd) v hv hn he))
  intro τ i hi
  rw [← (Y.dual_tensor_hom X).localHT, hy.dual.localHT_tensor hx, hy.localHT_dual,
    hy', Multiset.map_singleton, Multiset.singleton_bind] at hi
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hi
  specialize ht τ b hb
  omega

private lemma line [LocalAvatar]
    (hx : X.LocalGeometric) (g : LocalWeil K) (hg : deg g = 1)
    (x : QpBar p) (a : PEmbedding p K → ℤ)
    (ht : ∀ τ b, b ∈ X.localHT τ → b ≤ a τ)
    (hb : ‖x‖ = ‖(LocalWeil.classArith K g : K)‖ ^ (∑ᶠ τ, a τ))

    (f : QpBar p → ℝ) (hp : ∀ y (n : ℕ), f (y ^ n) = n * f y)
    (hr : (X.localWD.r.roots g).filter (fun y ↦ f y = f x) = {x})
    (hm : q (LocalWeil K) * x ∉ X.localWD.r.roots g) :
    ∃ Z : FRep (QpBar p) (AbsGal K), Z.LocalGeometric ∧ Z.dim = 1 ∧
      (∀ τ, Z.localHT τ = {a τ}) ∧ Z.localWD.r.roots g = {x} ∧ Z.Embeds X := by
  obtain ⟨L, hg', hs, v, hv, hn, he⟩ := eigenline _ f hp g hg x hr hm
  obtain ⟨Z, hd, hz, ht', he'⟩ :=
    AvatarLocal.prescribe L hs a g (show 0 < deg g by omega) (by rwa [hg'])
  refine ⟨Z, hz, hd, ht', ?_, embedLine hx hz hd ht' ht hv hn (fun w ↦ by rw [he, he'])⟩
  have d : (Z.localWD.r.roots g).card = 1 := by rw [FRep.card_roots, hz.localWD_dim, hd]
  obtain ⟨z, ez⟩ := Multiset.card_eq_one.mp d
  have s := Z.localWD.r.sum_roots g
  rw [ez, Multiset.sum_singleton, he', hg'] at s
  rwa [← s]

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon


/-!
## The wedge kernel

Using the determinant line that lifts the top spectral line in an exterior power,
construct the local subrepresentation for that cut. Its dimension and labels
can both be read off from the line.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open Function

section

variable {k G : Type} [Field k] [Group G] {X Y : FRep k G} {r : ℕ}

private lemma iso_of_same_range {Z : FRep k G} (f : X.Hom Z) (g : Y.Hom Z)
    (hf : Injective f) (hg : Injective g) (h : X.dim = Y.dim)
    (le : f.range ≤ g.range) : X.Iso Y := by
  have e : X.Iso (Z.sub f.range) := ⟨f.equivRange hf⟩
  have e' : Y.Iso (Z.sub g.range) := ⟨g.equivRange hg⟩
  rw [e.dim, e'.dim] at h
  have eq : f.range = g.range := by
    exact Subrepresentation.ext (Submodule.eq_of_le_of_finrank_eq le h)
  rw [eq] at e
  exact e.trans e'.symm


private lemma wedge_kernel (hd : Y.dim = 1) (h : Y.Embeds (X.exterior r)) :
    ∃ f : X.Hom (Y.linHom (X.exterior (r + 1))),
      (X.sub f.ker).dim ≤ r ∧
      ((X.sub f.ker).dim = r → Y.Iso ((X.sub f.ker).exterior r)) := by
  obtain ⟨j, hj⟩ := h
  let w := (X.wedge r).comp (X.idHom.tensorMap j)
  let f := FRep.Hom.curry w
  refine ⟨f, ?_⟩
  have ann (y : Y) (hy : j y ≠ 0) :=
    exteriorPower.finrank_mem_of_wedge_eq_zero (k := k) (n := r) (M := X)
      (j y) hy f.ker.toSubmodule (by
        intro x hx
        have e := FRep.Hom.linEval_curry w x y
        change Y.linEval _ (f x) y =
          (TensorProduct.lift (exteriorPower.wedge k r))
            (TensorProduct.map LinearMap.id j.toLinearMap (TensorProduct.tmul k x y)) at e
        rw [show f x = 0 from hx, map_zero, LinearMap.zero_apply,
          TensorProduct.map_tmul, TensorProduct.lift.tmul] at e
        exact e.symm)
  constructor
  · have : Nontrivial Y := Module.nontrivial_of_finrank_pos
      (by change 0 < Y.dim; rw [hd]; decide)
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    exact (ann y ((map_ne_zero_iff _ hj).mpr hy)).1
  · intro he
    refine iso_of_same_range j ((X.subtype f.ker).exterior r) hj
      (FRep.Hom.exterior_injective r (X.subtype_injective _)) ?_ ?_
    · rw [hd, FRep.dim_exterior, he, Nat.choose_self]

    · rintro _ ⟨y, rfl⟩
      by_cases hy : j y = 0
      · exact ⟨0, (map_zero _).trans hy.symm⟩
      exact (ann y hy).2 he

end


variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]
  {X Y Z : FRep (QpBar p) (AbsGal K)}

public lemma roots_ses (e : X.SES Y Z) (hy : Y.LocalGeometric) (g : LocalWeil K) :
    Y.localWD.r.roots g = X.localWD.r.roots g + Z.localWD.r.roots g := by
  obtain ⟨hx, hz⟩ := e.localGeometric hy
  exact (hx.localWD_SES hy hz e).r.roots g

private lemma filter_le_ker (hx : X.LocalGeometric) (hy : Y.LocalGeometric)
    (f : X.Hom Y) (g : LocalWeil K) (P : QpBar p → Prop) [DecidablePred P]
    (h : ∀ x ∈ Y.localWD.r.roots g, ¬P x) :
    (X.localWD.r.roots g).filter P ≤ (X.sub f.ker).localWD.r.roots g := by
  rw [roots_ses f.ses_ker_range hx, Multiset.filter_add]
  rw [roots_ses (Y.ses_sub_quot f.range) hy] at h
  have : ((Y.sub f.range).localWD.r.roots g).filter P = 0 := by
    refine Multiset.filter_eq_nil.mpr fun x hx' ↦ ?_
    exact h x (Multiset.mem_add.mpr (.inl hx'))
  rw [this, add_zero]
  exact Multiset.filter_le _ _


private lemma localWDRange_cut (hx : X.LocalGeometric) {S : X.Subrep}
    (g : LocalWeil K) (P : QpBar p → Prop) [DecidablePred P]
    (h : (X.sub S).localWD.r.roots g = (X.localWD.r.roots g).filter P) :
    X.localWDRange S = cut (X.localWD.r.ρ g) P :=
  let f := X.subtype S
  range_eq_cut _ _ P ((X.sub S).localWDMap f).r.toLinearMap
    ((X.sub S).localWDMap f |>.intertwine g)
    (((hx.sub S).localWDMap_injective hx f).mpr (X.subtype_injective S)) h

private lemma le_of_localWDRange_le (hx : X.LocalGeometric) {S T : X.Subrep}
    (h : X.localWDRange S ≤ X.localWDRange T) :
    S ≤ T := by
  let π := X.mkQ T
  let i := X.subtype S
  let j := X.subtype T
  have he := (X.shortExact_sub_quot T).exact
  have ew := ((hx.sub T).localWDMap_exact hx (hx.quot T) j π).mpr he
  have z : π.comp i = 0 := by
    apply ((hx.sub S).localWDMap_eq_zero (hx.quot T) _).mp
    rw [(hx.sub S).localWDMap_comp hx (hx.quot T)]
    apply WD.Hom.ext
    intro x
    exact (ew _).mpr (h ⟨x, rfl⟩)
  intro x hx'
  have hx0 : π x = 0 := by
    change π.comp i ⟨x, hx'⟩ = 0
    rw [z]; rfl
  obtain ⟨y, rfl⟩ := (he _).mp hx0
  exact y.property


private lemma step_of_line (hx : X.LocalGeometric) (r : ℕ)
    (g : LocalWeil K) (P : QpBar p → Prop) [DecidablePred P]
    (hc : ((X.localWD.r.roots g).filter P).card = r)
    (hy : Y.LocalGeometric) (hd : Y.dim = 1) (he : Y.Embeds (X.exterior r))
    (ht : ∀ τ, Y.localHT τ = {(X.localHT τ).highSum r})
    (hn : ∀ z ∈ (Y.linHom (X.exterior (r + 1))).localWD.r.roots g, ¬P z) :
    ∃ S : X.Subrep, (X.sub S).dim = r ∧
      (X.sub S).localWD.r.roots g = (X.localWD.r.roots g).filter P ∧
      (∀ τ, (X.sub S).localHT τ = (X.localHT τ).lastN r) := by
  obtain ⟨f, hdim, hi⟩ := wedge_kernel hd he
  have hle := filter_le_ker hx (hy.linHom (hx.exterior _)) f g P hn
  have d : (X.sub f.ker).dim = r := by
    have h := Multiset.card_le_card hle
    rw [hc, FRep.card_roots, (hx.sub _).localWD_dim] at h
    exact le_antisymm hdim h
  refine ⟨_, d, (Multiset.eq_of_le_of_card_le hle (by
    rw [hc, FRep.card_roots, (hx.sub _).localWD_dim, d])).symm, fun τ ↦ ?_⟩
  generalize f.ker = S at hi d ⊢
  have c := ((hx.sub S).localHT_card τ).trans d
  have t := ht τ
  rw [(hi d).localHT, (hx.sub _).localHT_exterior, ← c, Multiset.powersetCard_self,
    Multiset.map_singleton, Multiset.singleton_inj] at t

  have le := (X.ses_sub_quot S).isSubquotient_left.localHT_le hx τ
  have eq := Multiset.eq_lastN le t.symm
  rwa [c] at eq

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon


/-! ## Constructing the flag -/

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset

variable {α β : Type*}

public lemma highSum_map [LinearOrder α] [AddCommGroup α]
    [LinearOrder β] [AddCommGroup β] (f : α →+ β) (hf : Monotone f)
    (s : Multiset α) (k : ℕ) :
    (s.map f).highSum k = f (s.highSum k) := by
  rw [highSum_eq_sub, highSum_eq_sub, map_sub, card_map, lowSum_map f hf, map_multiset_sum]

public lemma mem_lastN_mono [LinearOrder α] [Zero α] {s : Multiset α}
    {r t : ℕ} (le : r ≤ t) {x} (h : x ∈ s.lastN r) :
    x ∈ s.lastN t := by
  obtain ⟨i, hi, rfl⟩ := mem_tabulate.mp h
  exact mem_tabulate.mpr ⟨s.card-r+i-(s.card-t), by omega, congrArg _ (by omega)⟩


public lemma HasBreak.filter_lastN [LinearOrder α] [Zero α]
    {s : Multiset α} {k r : ℕ} (hb : s.HasBreak k) (e : k + r = s.card) :
    s.filter (· ∈ s.lastN r) = s.lastN r := by
  obtain rfl : r = s.card - k := by omega
  have h : (s.firstN k).filter (· ∈ s.lastN (s.card - k)) = 0 :=
    filter_eq_nil.mpr fun x hx hx' ↦ lt_irrefl x (hb.lt hx hx')
  conv => lhs; arg 2; rw [← firstN_add_lastN_sub s k]
  rw [filter_add, h, zero_add]
  exact filter_eq_self.mpr fun _ h ↦ h

public lemma HasBreak.gap {s : Multiset ℝ} {k r : ℕ}
    (hb : s.HasBreak k) (e : k + r = s.card) (hr : r < s.card)
    {x} (hx : x ∈ s.lastN r) :
    s.highSum (r + 1) < s.highSum r + x := by
  obtain _ | k := k
  · omega
  have : s.orderStat k < x :=
    hb.lt (mem_tabulate.mpr ⟨k, by omega, rfl⟩)
      (by rwa [show s.card - k.succ = r by omega])
  rw [highSum_eq_sub, highSum_eq_sub, show s.card - r = k + 1 by omega, lowSum_succ,
    show s.card - (r + 1) = k by omega]
  linarith

end OAI.NumberTheory.Langlands.Extensions.Multiset


namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open Analysis.Langlands

open Multiset LocalWeil WeilDegree
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
attribute [local instance] PEmbedding.fintype

public lemma balance_p [LocalReciprocity] (v : FinPlace F) (hp : v.p.val = p)
    (g : LocalWeil v.Comp) (hg : deg g = 1) (a : PEmbedding p v.Comp → ℤ)
    (x : QpBar p) (hx : x ≠ 0)
    (h : padSlope v.q (RingHom.id _) x = 𝔼 τ, (a τ : ℝ)) :
    ‖x‖ = ‖(classArith v.Comp g : v.Comp)‖ ^ (∑ᶠ τ, a τ) := by
  have eq := congrArg Multiplicative.toAdd (LocalReciprocity.localTime_classArith v.Comp g)
  have dg : (degree v.Comp g).toAdd = 1 := hg
  rw [localTime_norm, ntime_apply_na, dg, v.resCard_comp, Int.cast_one, one_mul] at eq
  have hp' : (resChar v.Comp).val = p := by rwa [v.resChar_comp]
  have hc : Fintype.card (PEmbedding p v.Comp) = absDegree v.Comp := by
    rw [← Nat.card_eq_fintype_card, card_pEmbedding hp']
  have nlog : Real.log (v.q : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast v.one_lt_q)).ne'
  have nd : (absDegree v.Comp : ℝ) ≠ 0 := by exact_mod_cast (absDegree_pos v.Comp).ne'

  apply Real.log_injOn_pos (norm_pos_iff.mpr hx)
    (zpow_pos (norm_pos_iff.mpr (Units.ne_zero _)) _)
  rw [Real.log_zpow, finsum_eq_sum_of_fintype]
  rw [padSlope, RingHom.id_apply, Finset.expect_eq_sum_div_card, Finset.card_univ, hc,
    ← Int.cast_sum, div_eq_div_iff nlog nd, ← eq] at h
  apply mul_left_cancel₀ nd
  linarith


section Exponents

variable (v : FinPlace F) (i : QpBar p →+* ℂ)
local notation "f" => complexExp v.q i

private lemma highest {s t : Multiset (QpBar p)} (hn : 0 ∉ s) {k r : ℕ}
    (hb : (s.map f).HasBreak k) (e : k + r = s.card)
    (ht : t ≤ s) (hc : t.card = r)
    (hw : f t.prod = (s.map f).highSum r) :
    let E := (s.powersetCard r).map prod
    E.filter (fun y ↦ f y = f t.prod) = {t.prod} ∧ v.q * t.prod ∉ E := by
  intro E
  have em : E.map f = ((s.map f).powersetCard r).map sum :=
    map_log_exterior f (fun _ _ ↦ complexExp_mul _ _) hn r
  constructor
  · have hm : t.prod ∈ E := mem_map.mpr ⟨t, mem_powersetCard.mpr ⟨ht, hc⟩, rfl⟩
    have c : (E.map f).count (f t.prod) = 1 := by
      rw [em, hw]
      rw [show r = (s.map f).card - k by rw [card_map]; omega]
      exact hb.count_highSum
    have cf : (E.filter (fun y ↦ f y = f t.prod)).card = 1 := by
      rw [count_map] at c
      simpa only [eq_comm] using c
    obtain ⟨x, ex⟩ := card_eq_one.mp cf
    have hm' : t.prod ∈ E.filter (fun y ↦ f y = f t.prod) := mem_filter.mpr ⟨hm, rfl⟩
    rw [ex, mem_singleton] at hm'
    exact ex.trans (by rw [hm'])

  · intro h
    have m := mem_map_of_mem f h
    rw [em] at m
    have hm := le_highSum m
    have hq : (v.q : QpBar p) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans v.one_lt_q).ne'
    have hne := prod_ne_zero (fun hm ↦ hn (mem_of_le ht hm))
    rw [complexExp_mul _ _ hq hne, complexExp_base _ _ v.one_lt_q, hw] at hm
    linarith


private lemma lower {s : Multiset (QpBar p)} (hn : 0 ∉ s) {k r : ℕ}
    (hb : (s.map f).HasBreak k) (e : k + r = s.card)
    {x} (hx : x ≠ 0)
    (hw : f x = (s.map f).highSum r)
    {z} (hz : z ∈ ({x⁻¹} : Multiset (QpBar p)).tensor ((s.powersetCard (r+1)).map prod)) :
    f z ∉ (s.map f).lastN r := by
  obtain ⟨y, hy, _, hy', rfl⟩ := mem_tensor.mp hz
  obtain rfl := mem_singleton.mp hy
  obtain ⟨t, ht, rfl⟩ := mem_map.mp hy'
  obtain ⟨hle, hc⟩ := mem_powersetCard.mp ht
  have hr := card_le_card hle
  have tn : 0 ∉ t := fun hm ↦ hn (mem_of_le hle hm)
  have h : f t.prod ≤ (s.map f).highSum (r+1) := by
    rw [log_prod f (fun _ _ ↦ complexExp_mul _ _) tn]
    simpa only [card_map, hc] using sum_le_highSum (map_le_map hle («f» := complexExp v.q i))
  intro hm
  have gap := hb.gap (by rwa [card_map]) (by rw [card_map]; omega) hm
  rw [complexExp_mul _ _ (inv_ne_zero hx) (prod_ne_zero tn), complexExp_inv, hw] at gap
  linarith

end Exponents


variable [PeriodRings] [LocalWDData]
  [GeoAPI] [LocalWDTheory] [LocalWDExteriorAPI]
  [InvariantLift] [LocalAvatar]

private lemma localStep {v : FinPlace F} {X : FRep (QpBar p) (AbsGal v.Comp)}
    (hx : X.LocalGeometric)
    {g : LocalWeil v.Comp} (hg : deg g = 1) (i : QpBar p →+* ℂ)
    (k r : ℕ) :
    let s := X.localWD.r.roots g
    let f := complexExp v.q i
    let P := fun z ↦ f z ∈ (s.map f).lastN r
    let t := s.filter P
    (s.map f).HasBreak k →
    k + r = s.card →
    t.card = r →
    f t.prod = (s.map f).highSum r →
    ‖t.prod‖ = ‖(classArith v.Comp g : v.Comp)‖ ^ (∑ᶠ τ, (X.localHT τ).highSum r) →
    ∃ S : X.Subrep, (X.sub S).dim = r ∧
      (X.sub S).localWD.r.roots g = t ∧
      (∀ τ, (X.sub S).localHT τ = (X.localHT τ).lastN r) := by
  intro s f P t hb e hc hw hbal
  have hn : 0 ∉ s := FRep.zero_notMem_roots _ _
  have hle : t ≤ s := filter_le ..
  obtain ⟨hr, hm⟩ := highest v i hn hb e hle hc hw
  have ht : ∀ τ b, b ∈ (X.exterior r).localHT τ → b ≤ (X.localHT τ).highSum r := by
    intro τ b h
    rw [hx.localHT_exterior] at h
    exact le_highSum h

  have eq : q (LocalWeil v.Comp) = v.q := v.resCard_comp
  obtain ⟨Z, hz, hd, hz', er, he⟩ :=
    line (hx.exterior r) g hg t.prod (fun τ ↦ (X.localHT τ).highSum r)
      ht hbal f (fun _ _ ↦ complexExp_pow ..)
      (by rw [(hx.localWD_exterior _).roots, FRep.roots_exterior]; exact hr)
      (by rw [(hx.localWD_exterior _).roots, FRep.roots_exterior, eq]; exact hm)
  refine step_of_line hx r g P hc hz hd he hz' ?_
  rw [(hz.localWD_linHom (hx.exterior _)).r.roots, WD.r_linHom,
    ← (FRep.dual_tensor_hom _ _).roots, FRep.roots_tensor, FRep.roots_dual, er, map_singleton,
    (hx.localWD_exterior _).roots, FRep.roots_exterior]
  intro z hz'
  exact lower v i hn hb e (prod_ne_zero (fun hx ↦ hn (mem_of_le hle hx))) hw hz'


variable [LocalReciprocity]
variable {X : FRep (QpBar p) (AbsGal F)} {v : FinPlace F}
  {g : LocalWeil v.Comp} {i : QpBar p →+* ℂ}

omit [LocalWDData] [LocalWDTheory] [LocalWDExteriorAPI] [InvariantLift] [LocalAvatar]
  [LocalReciprocity] in
private lemma high_fiber (v : FinPlace F) (hx : X.Geometric) (r : ℕ) :
    (X.fiberHT v (RingHom.id _)).highSum r =
      𝔼 τ, ((((X.loc v).localHT τ).highSum r) : ℝ) := by
  rw [FRep.fiberHT, highSum_orderMean (fun _ _ ↦ by rw [card_map, hx.ht_card]),
    v.expect_labelFiber]
  refine Finset.expect_congr rfl fun τ _ ↦ ?_
  rw [v.labelFiberEquiv_id, ← FRep.ht_local]
  exact highSum_map (Int.castAddHom ℝ) Int.cast_mono _ _

variable
    (hx : X.Geometric) (hg : deg g = 1)
    (hp : v.p.val = p →
      ((X.wd v).r.roots g).Paired
        (complexExp v.q i) (padSlope v.q (RingHom.id _))
        X.meanHT (X.fiberHT v (RingHom.id _)))
    (hu : v.p.val ≠ p → ∀ x ∈ (X.wd v).r.roots g, ‖x‖ = 1)

include hx hg hp hu


private lemma step {k} (hk : k ∈ X.contacts v g i) :
    let r := X.dim - k
    let t := ((X.wd v).r.roots g).filter
      (fun z ↦ complexExp v.q i z ∈ (X.wdExponents v g i).lastN r)
    ∃ S : (X.loc v).Subrep, ((X.loc v).sub S).dim = r ∧
      ((X.loc v).sub S).localWD.r.roots g = t ∧
      (∀ τ, ((X.loc v).sub S).localHT τ = ((X.loc v).localHT τ).lastN r) := by
  intro r t
  obtain ⟨le, hb, he⟩ := hk
  let s := (X.wd v).r.roots g
  let f := complexExp v.q i
  let L := X.wdExponents v g i
  have d : s.card = X.dim :=
    ((X.wd v).r.card_roots _).trans (hx.loc v).localWD_dim
  have c : L.card = X.dim := (card_map ..).trans d
  have e : k + r = s.card := by omega
  have et : t.map f = L.lastN r := by
    change (s.filter _).map _ = _
    exact (filter_map _ _ _).symm.trans (hb.filter_lastN (show k + r = L.card by omega))
  have hc : t.card = r := by rw [← card_map (f := f), et, card_lastN, min_eq_left (by omega)]
  have hs : (t.map f).sum = L.highSum r := by rw [et]; rfl
  have ht : t ≤ s := filter_le ..
  have hn : 0 ∉ t := fun hm ↦ (X.wd v).r.zero_notMem_roots g (mem_of_le ht hm)
  refine localStep (hx.loc v) hg i k r hb e hc
    ((log_prod f (fun _ _ ↦ complexExp_mul _ _) hn).trans hs) ?_

  change ‖t.prod‖ = _
  by_cases h : v.p.val = p
  · have hmajor : L.MajorizedBy X.meanHT := (hp h).left
    have eh : (t.map f).sum = X.meanHT.highSum t.card := by
      change L.lowSum k = _ at he
      rw [hc, hs, highSum_eq_sub, highSum_eq_sub, hmajor.sum_eq, ← hmajor.card_eq,
        show L.card - r = k by omega, he]
    refine balance_p v h g hg (fun τ ↦ ((X.loc v).localHT τ).highSum r)
      t.prod (prod_ne_zero hn) ?_
    rw [← high_fiber v hx r, log_prod _ (fun _ _ ↦ padSlope_mul _ _) hn]
    simpa only [hc] using (hp h).high ht eh
  · have : IsEmpty (PEmbedding p v.Comp) := by
      rw [← not_nonempty_iff, PEmbedding.nonempty_iff, v.resChar_comp]
      exact h
    rw [finsum_of_isEmpty, zpow_zero]
    rw [show ‖t.prod‖ = (t.map norm).prod from map_multiset_prod normHom t]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨_, hy, rfl⟩ := mem_map.mp hx
    exact hu h _ (mem_of_le ht hy)


public theorem contact :
    Nonempty (X.ContactFlag v g i) ∧
    ∀ (flag : X.ContactFlag v g i) (k : X.contacts v g i),
      ((X.loc v).sub (flag.step k)).localWD.r.roots g =
        ((X.wd v).r.roots g).filter
          (fun z ↦ complexExp v.q i z ∈ (X.wdExponents v g i).lastN (X.dim - k)) := by
  choose S hd hr ht using fun k : X.contacts v g i ↦ step hx hg hp hu k.property
  have range (k : X.contacts v g i) :
      (X.loc v).localWDRange (S k) = X.wdUpper v g i k :=
    localWDRange_cut (hx.loc v) g _ (hr k)
  constructor
  · refine ⟨⟨S, ?_, ?_, hd, ht⟩⟩
    · intro k l h
      refine le_of_localWDRange_le (hx.loc v) ?_
      rw [range, range]
      exact cut_mono _ fun _ _ ↦ mem_lastN_mono (Nat.sub_le_sub_left h _)
    · intro k T
      rw [← range]
      exact ⟨fun e ↦ le_antisymm (le_of_localWDRange_le (hx.loc v) e.le)
        (le_of_localWDRange_le (hx.loc v) e.ge), by rintro rfl; rfl⟩
  intro flag k
  rw [← (flag.range k _).mp (range k)]
  exact hr k

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

