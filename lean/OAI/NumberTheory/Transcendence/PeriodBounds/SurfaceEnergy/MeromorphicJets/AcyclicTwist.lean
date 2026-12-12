module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ResidueDuality
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Constructing acyclic lines by twisting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Function Module
namespace Line

variable [IsSurface S] [CompactSpace S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

def samples (L : Line S) (d : Finset S) : L.globals →ₗ[ℂ] (d → ℂ) :=
  LinearMap.pi fun x => (LinearMap.proj x.val).comp L.globals.subtype

def Sampled (L : Line S) (d : Finset S) : Prop := Bijective (L.samples d)

lemma samples_away (L : Line S) {W : Set S} (hW : W.Finite) :
    ∃ d, L.Sampled d ∧ ∀ x ∈ d, x ∉ W := by
  have := L.finite_globals
  let v : S → Module.Dual ℂ L.globals := fun x => (LinearMap.proj x).comp L.globals.subtype
  obtain ⟨d,hd,-,hv,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℂ v) (empty_subset Wᶜ)
  have hf : d.Finite := LinearIndependent.finite hi
  obtain ⟨d,rfl⟩ : ∃ t : Finset S, ↑t = d := ⟨hf.toFinset,hf.coe_toFinset⟩
  have inj : Injective (L.samples d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    have out (x) (hx : x ∉ W) : v x s = 0 := by
      refine Submodule.span_induction (p := fun w _ => w s = 0) ?_ rfl ?_ ?_
        (hv ⟨_,hx,rfl⟩)
      · rintro _ ⟨_,hy,rfl⟩
        exact congrFun hs ⟨_,hy⟩
      · intros; simp_all only [LinearMap.add_apply,add_zero]
      · intros; simp_all only [LinearMap.smul_apply,smul_zero]
    refine Subtype.ext (funext fun x => (s.property x).point_eq regular_zero ?_)
    exact (show ∀ᶠ y in cofinite, y ∉ W from
      (show Wᶜ ∈ cofinite by rwa [mem_cofinite,compl_compl]))
      |>.filter_mono (nhdsNE_le_cofinite x) |>.mono out
  refine ⟨d,⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩,fun _ hx => hd hx⟩
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_
  have ind : LinearIndependent ℂ (fun x : d => v x) := hi
  simpa using ind.fintype_card_le_finrank

omit [IsSurface S] [CompactSpace S] in
lemma Sampled.card {d : Finset S} (h : L.Sampled d) : d.card = finrank ℂ L.globals := by
  simpa using (LinearEquiv.ofBijective (L.samples d) h).symm.finrank_eq

omit [IsSurface S] [CompactSpace S] in
lemma Sampled.zero {d : Finset S} (h : L.Sampled d)
    (hs : ∀ x, L.Regular s x) (hz : ∀ x ∈ d, s x = 0) : s = 0 :=
  have he : (⟨s,hs⟩ : L.globals) = 0 := h.1 (funext fun x => hz _ x.property)
  congrArg Subtype.val he

omit [IsSurface S] [CompactSpace S] in
lemma Sampled.lit {d : Finset S} (h : L.Sampled d) (hx : x ∈ d) :
    ∃ s, (∀ y, L.Regular s y) ∧ s x = 1 ∧ ∀ y ∈ d, y ≠ x → s y = 0 := by
  classical
  obtain ⟨s,hs⟩ := h.2 (fun y => if (y : S) = x then 1 else 0)
  exact ⟨_,s.property, (congrFun hs ⟨x,hx⟩).trans (ite_eq_left rfl),
    fun y hy hn => (congrFun hs ⟨y,hy⟩).trans (ite_eq_right hn)⟩

omit [CompactSpace S] in
lemma Sampled.zero_safe {d : Finset S} (h : L.Sampled d)
    (hs : ∀ x, L.Safe s x) (hz : ∀ x ∈ d, L.Low s x 1) (x : S) :
    s =ᶠ[𝓝[≠] x] 0 := by
  rw [← h.zero (fun y => (hs y).mend) (fun y hy =>
    (hs y).mend.one.mp ((hz y hy).congr (hs y).mero.mend_eq.symm))]
  exact (hs x).mero.mend_eq.symm

/-- Simple poles at dual sampling points are removable. -/
lemma Dual.release (d : L.Dual M) {P : Finset S} (hp : M.Sampled P)
    (hin : ∀ x ∈ P, L.Low s x (-1)) (hout : ∀ x ∉ P, L.Safe s x) (x : S) :
    L.Safe s x := by
  by_cases hx : x ∈ P
  · obtain ⟨t,ht,h1,hz⟩ := hp.lit hx
    have hs (y) : L.Mero s y := by
      by_cases hy : y ∈ P
      · exact (hin y hy).mero
      · exact (hout y hy).mero
    by_contra hn
    have hv : (K S).Step (s*t) x (-1) :=
      (d.mix x).step ((hin _ hx).step hn) (Frame.step ⟨ht _,by simp [h1]⟩)
    have hh := chart x
    refine hv.coeff_ne hh (frame_dh hh)
      (residue_one (d.product hs (fun y => (ht y).mero)) hh (fun y hy => ?_))
    by_cases h : y ∈ P
    · exact (d.mix y).low (hin _ h) ((ht y).one.mpr (hz y h hy))
    · exact (d.mix y).low (hout _ h) (ht y).safe
  · exact hout _ hx

/-- Divisor with constant value k on P and zero elsewhere. -/
def stake (P : Finset S) (k : ℤ) : Divs S := Finsupp.indicator P (fun _ _ => k)

variable {P N : Finset S} {k : ℤ}

section
omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]

lemma stake_in (hx : x ∈ P) : stake P k x = k := Finsupp.indicator_of_mem hx _
lemma stake_out (hx : x ∉ P) : stake P k x = 0 := Finsupp.indicator_of_notMem hx _

lemma stake_degree (P : Finset S) : ∑ᶠ x, stake P 1 x = P.card := by
  rw [finsum_eq_sum_of_support_subset _ (s := P), Finset.sum_congr rfl (fun _ => stake_in)]
  · simp
  exact fun _ h => by_contra (fun hn => h (stake_out hn))

lemma divs_finite (D : Divs S) : (Function.support D).Finite :=
  D.support.finite_toSet.subset (fun _ => Finsupp.mem_support_iff.mpr)

end

lemma Dual.leanTwist (d : L.Dual M) (hp : M.Sampled P) (hn : L.Sampled N)
    (hd : Disjoint P N) : (L.twist (stake P 1 - stake N 1)).NoGlobalSections := by
  intro s hs
  have hl (x) := twist_safe.mp (hs x).safe
  have hz (x) (hx : x ∈ N) : L.Low s x 1 := by
    have ho := Finset.disjoint_right.mp hd hx
    simpa [stake_in hx,stake_out ho] using hl x
  ext x : 1
  apply (hs x).point_eq regular_zero
  refine hn.zero_safe (d.release hp ?_ ?_) hz x
  · intro y hy
    simpa [stake_in hy,stake_out (Finset.disjoint_left.mp hd hy)] using hl y
  · intro y hy
    by_cases h : y ∈ N
    · exact (hz y h).mono (by decide)
    · simpa [stake_out hy,stake_out h,Safe] using hl y

lemma Dual.balance (d : L.Dual M) :
    ∃ D : Divs S, (∑ᶠ x, D x) = (finrank ℂ M.globals : ℤ) - finrank ℂ L.globals ∧
      (L.twist D).Acyclic := by
  obtain ⟨N,hn,-⟩ := L.samples_away finite_empty
  obtain ⟨P,hp,h⟩ := M.samples_away N.finite_toSet
  have hd : Disjoint P N := Finset.disjoint_left.mpr (fun _ hx => h _ hx)
  let D := stake P 1 - stake N 1
  refine ⟨D, ?_, d.leanTwist hp hn hd, (d.twist D).h1.mpr ?_⟩
  · simp only [D,Finsupp.sub_apply]
    rw [finsum_sub_distrib (divs_finite _) (divs_finite _), stake_degree, stake_degree, hp.card, hn.card]
  · unfold D
    rw [neg_sub]
    exact d.symm.leanTwist hn hp hd.symm

lemma exists_acyclic (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsSurface S] [CompactSpace S] : ∃ L : Line S, L.Acyclic :=
  have ⟨_,_,h⟩ := (dual_bare (S := S)).balance
  ⟨_,h⟩

lemma genus (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsSurface S] [CompactSpace S] : Genus S (finrank ℂ (K S).globals) :=
  ⟨_, fun _ => oneForm_iff.symm, (K S).finite_globals, rfl⟩

variable [ConnectedSpace S]

lemma rank_bare (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] [ConnectedSpace S] : finrank ℂ (bare S).globals = 1 := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  let v : (bare S).globals →ₗ[ℂ] ℂ := (LinearMap.proj x).comp (bare S).globals.subtype
  have hv : Bijective v := by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun s hs =>
        Subtype.ext (funext fun y => ?_)
      exact ((bare_constant s.property).apply_eq_of_preconnectedSpace y x).trans hs
    · exact fun z => ⟨⟨fun _ => z, fun _ => bare_reg.mpr hol_const⟩,rfl⟩
  rw [(LinearEquiv.ofBijective v hv).finrank_eq,finrank_self]

lemma exists_degree {n : ℕ} (hg : Genus S n) :
    ∃ L : Line S, L.Acyclic ∧ L.HasDegree (n-1 : ℤ) := by
  obtain ⟨W,hW,_,rfl⟩ := hg
  rw [show W = (K S).globals from SetLike.ext fun f => (hW f).trans oneForm_iff]
  obtain ⟨D,hD,ha⟩ := (dual_bare (S := S)).balance
  exact ⟨_,ha,by simpa [hD,rank_bare] using bare_twist_degree D⟩

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
