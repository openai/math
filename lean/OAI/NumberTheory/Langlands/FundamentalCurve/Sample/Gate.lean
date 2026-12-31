module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Separating observations with algebraic gates
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sample
open PrimeSpectrum

variable {R S : Type} [CommRing R] [CommRing S]

/-- Element vanishes on a neighborhood of a prime. -/
def Dark (p : PrimeSpectrum R) (a : R) : Prop :=
  ∃ b, b ∉ p.asIdeal ∧ a*b = 0

variable {p : PrimeSpectrum R} {a b : R}

@[simp] theorem dark_zero (p : PrimeSpectrum R) : Dark p 0 :=
  ⟨1,p.isPrime.one_notMem, zero_mul _⟩

theorem Dark.map {f : R →+* S} {q} (h : Dark (comap f q) a) : Dark q (f a) := by
  obtain ⟨b,hb,e⟩ := h
  exact ⟨f b,hb,by rw [← map_mul,e,map_zero]⟩

theorem Dark.add (h : Dark p a) (k : Dark p b) : Dark p (a+b) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨x*y,p.isPrime.mul_notMem hx hy,by
    rw [add_mul, ← mul_assoc, ex, mul_comm x y, ← mul_assoc, ey]
    simp⟩

theorem Dark.mul (h : Dark p a) (b : R) : Dark p (b*a) := by
  obtain ⟨x,hx,ex⟩ := h
  exact ⟨_,hx,by rw [mul_assoc,ex,mul_zero]⟩

theorem Dark.mul' (h : Dark p a) (b : R) : Dark p (a*b) := by
  rw [mul_comm]
  exact h.mul b

theorem Dark.mem (h : Dark p a) : a ∈ p.asIdeal := by
  obtain ⟨x,hx,ex⟩ := h
  by_contra hn
  exact p.isPrime.mul_notMem hn hx (by rw [ex]; exact Ideal.zero_mem _)


theorem Dark.notMem (h : Dark p (1-a)) : a ∉ p.asIdeal :=
  fun hn => p.isPrime.one_notMem (by simpa using p.asIdeal.add_mem h.mem hn)

theorem isOpen_dark (a : R) : IsOpen {p | Dark p a} :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨b,hb,e⟩ =>
    ⟨_,fun _ hx => ⟨b,hx,e⟩, (basicOpen b).isOpen,hb⟩

theorem eq_zero (h : ∀ p, Dark p a) : a = 0 := by
  let I : Ideal R :=
    { carrier := {b | a*b = 0}
      zero_mem' := mul_zero _
      add_mem' := fun (x : a*_ = _) (y : a*_ = _) => by simp [mul_add,x,y]
      smul_mem' := fun b _ (x : a*_ = _) => by simp [mul_left_comm a b, x] }
  have top : I = ⊤ := by
    by_contra hn
    obtain ⟨P,hP,le⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨x,hx,ex⟩ := h ⟨P,hP.isPrime⟩
    exact hx (le ex)
  have : a*1 = 0 := show 1 ∈ I by simp [top]
  simpa

theorem mul_zero_of_dark (h : ∀ p, Dark p a ∨ Dark p b) : a*b = 0 :=
  eq_zero fun p => (h p).elim (fun t => t.mul' _) (fun t => t.mul _)


def blackOut (K : Set (PrimeSpectrum R)) : Ideal R where
  carrier := {a | ∀ p ∈ K, Dark p a}
  zero_mem' _ _ := dark_zero _
  add_mem' x y p hp := (x p hp).add (y p hp)
  smul_mem' _ _ x p hp := (x p hp).mul _

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {f : PrimeSpectrum R → Y}

theorem separate (hf : Continuous f) {p q} (hne : f p ≠ f q) :
    ∃ a, a ∉ p.asIdeal ∧ Dark q a := by
  obtain ⟨U,V,ou,ov,pu,qv,d⟩ := t2_separation hne
  obtain ⟨_,⟨a,rfl⟩,pa,sa⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show p ∈ f ⁻¹' U from pu) (ou.preimage hf)
  obtain ⟨_,⟨b,rfl⟩,qb,sb⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show q ∈ f ⁻¹' V from qv) (ov.preimage hf)
  obtain ⟨n,e⟩ : IsNilpotent (a*b) := by
    rw [← basicOpen_eq_bot_iff,basicOpen_mul]
    exact le_bot_iff.mp (fun _ h => Set.disjoint_left.mp d (sa h.1) (sb h.2))
  exact ⟨a^n, p.asIdeal.primeCompl.pow_mem pa _, b^n, q.asIdeal.primeCompl.pow_mem qb _, by rw [← mul_pow,e]⟩


theorem meets (hf : Continuous f) {C : Set Y} (hc : IsClosed C)
    (h : blackOut (f ⁻¹' C) ≤ p.asIdeal) : f p ∈ C := by
  by_contra hne
  obtain ⟨a,ha⟩ := (hc.preimage hf).isCompact.elim_directed_cover
    (fun a : p.asIdeal.primeCompl => {q | Dark q (a : R)})
    (fun _ => isOpen_dark _)
    (by
      intro q hq
      obtain ⟨a,hpa,d⟩ := separate hf (show f p ≠ f q from fun e => hne (e ▸ hq))
      exact Set.mem_iUnion.mpr ⟨⟨a,hpa⟩,d⟩)
    (fun a b => ⟨a*b, fun _ ha => Dark.mul' ha b, fun _ hb => Dark.mul hb a⟩)
  exact a.property (h (fun _ hq => ha hq))


theorem gate (hf : Continuous f) {C D : Set Y} (hc : IsClosed C)
    (hd : IsClosed D) (d : Disjoint C D) :
    ∃ a, (∀ p, f p ∈ C → Dark p a) ∧ ∀ p, f p ∈ D → Dark p (1-a) := by
  have e : blackOut (f ⁻¹' C) ⊔ blackOut (f ⁻¹' D) = ⊤ := by
    by_contra h
    obtain ⟨P,hP,le⟩ := Ideal.exists_le_maximal _ h
    exact Set.disjoint_left.mp d (meets (p := ⟨P,hP.isPrime⟩) hf hc
      (le_sup_left.trans le)) (meets hf hd (le_sup_right.trans le))
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp
    (show 1 ∈ blackOut (f ⁻¹' C) ⊔ blackOut (f ⁻¹' D) by simp [e])
  exact ⟨a,ha, by rw [← eq,add_sub_cancel_left]; exact hb⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sample

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sample

open PrimeSpectrum

/-- The rank debit inequality, with rank expressed as distance from zero. -/
class Debit (R : Type) [Ring R] [MetricSpace R] : Prop where
  sub (a b : R) : dist (a-b) 0 = dist a b
  split (d : R) {c x : R} : c*d = c → d*x = x → c*x = 0 →
    dist c 0 + dist x 0 ≤ dist d 0

section
variable {R : Type} [Ring R] [MetricSpace R] [Debit R]

instance (s : Subring R) : Debit s where
  sub a b := Debit.sub a.val b.val
  split d _ _ h k t := Debit.split d.val (congrArg Subtype.val h)
    (congrArg Subtype.val k) (congrArg Subtype.val t)

theorem Debit.bound (a : R) : dist a 0 ≤ dist (1 : R) 0 := by
  simpa using Debit.split 1 (mul_one a) (one_mul 0) (mul_zero _)

/-- Rank convergence principle. -/
theorem absorbing_cauchy {ι : Type*} {F : Filter ι} [F.NeBot] (u : ι → R)
    (h : ∀ i, ∀ᶠ j in F, u i * u j = u i ∧ u j * u i = u i) :
    Cauchy (F.map u) := by
  let V := Set.range (fun i => dist (u i) 0)
  have b : BddAbove V := ⟨_, by rintro _ ⟨i,rfl⟩; exact Debit.bound _⟩
  have : Nonempty ι := Filter.nonempty_of_neBot F

  refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (s := V) (range_nonempty _)
    (sub_lt_self (sSup V) hε)
  refine ⟨u '' {j | u j * u i = u i},image_mem_map ((h i).mono fun _ => And.right), ?_⟩
  rintro _ ⟨j,(hj : _ = _),rfl⟩ _ ⟨k,(hk : _ = _),rfl⟩
  obtain ⟨r,⟨-,ei⟩,⟨ej,-⟩,ek,-⟩ := ((h i).and ((h j).and (h k))).exists
  rw [← Debit.sub]
  exact lt_of_add_lt_add_right ((Debit.split (c := u j - u k) (u r)
    (by rw [sub_mul,ej,ek]) ei (by rw [sub_mul,hj,hk,sub_self])).trans_lt
    ((le_csSup b ⟨r,rfl⟩).trans_lt (sub_lt_iff_lt_add'.mp hi)))

end

variable {R : Type} [CommRing R]

/-- Compact Hausdorff image of the spectrum. -/
abbrev Face (R : Type) [CommRing R] := StoneCech (PrimeSpectrum R)

abbrev point : PrimeSpectrum R → Face R := stoneCechUnit

theorem point_cont : Continuous (point (R := R)) := continuous_stoneCechUnit

theorem point_surj : Function.Surjective (point (R := R)) :=
  fun _ => (isCompact_range point_cont).isClosed.closure_subset (denseRange_stoneCechUnit _)

theorem face_lift {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {f : PrimeSpectrum R → Y} (h : Continuous f) :
    ∃ g : Face R → Y, Continuous g ∧ ∀ p, g (point p) = f p := by
  have : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range h)
  exact ⟨_,continuous_subtype_val.comp (continuous_stoneCechExtend h.rangeFactorization),
    fun p => congrArg Subtype.val (congrFun (stoneCechExtend_extends h.rangeFactorization) p)⟩

/-- Event of truth. -/
def lit (a : R) : Set (Face R) := point '' (basicOpen a).carrier

theorem lit_spec {a : R} (ha : IsIdempotentElem a) :
    IsClopen (lit a) ∧ ∀ p, point p ∈ lit a ↔ p ∈ basicOpen a := by
  classical
  let B : Set (PrimeSpectrum R) := (basicOpen a).carrier
  have h : IsClopen B := isClopen_iff.mpr ⟨_,ha,rfl⟩
  let f : PrimeSpectrum R → Bool := B.piecewise (fun _ => true) (fun _ => false)

  obtain ⟨g,c,e⟩ := face_lift (f := f) (by
    apply Continuous.piecewise _ continuous_const continuous_const
    rw [h.frontier_eq]
    simp)
  have b (p) : point p ∈ g ⁻¹' {true} ↔ p ∈ B := by simp [e,f,Set.piecewise]
  have eq : lit a = g ⁻¹' {true} := by
    change point '' B = _
    rw [← Set.image_preimage_eq (g ⁻¹' {true}) point_surj]
    congr
    exact Set.ext (fun _ => (b _).symm)
  rw [eq]
  exact ⟨(isClopen_discrete _).preimage c, b⟩


variable {a b : R}

theorem lit_ext (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (eq : lit a = lit b) : a = b :=
  basicOpen_injOn_isIdempotentElem ha hb (SetLike.ext fun _ => by
    rw [← (lit_spec ha).2,← (lit_spec hb).2,eq])

theorem lit_mul (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    lit (a*b) = lit a ∩ lit b := by
  ext x
  obtain ⟨p,rfl⟩ := point_surj x
  rw [(lit_spec (ha.mul hb)).2, mem_inter_iff, (lit_spec ha).2, (lit_spec hb).2, basicOpen_mul]
  rfl

theorem lit_sub (ha : IsIdempotentElem a) : lit (1-a) = (lit a)ᶜ := by
  ext x
  obtain ⟨p,rfl⟩ := point_surj x
  rw [(lit_spec ha.one_sub).2, mem_compl_iff, (lit_spec ha).2]
  change p ∈ ((basicOpen (1-a)) : Set _) ↔ ¬(a ∉ p.asIdeal)
  rw [← zeroLocus_eq_basicOpen_of_isIdempotentElem a ha]
  simp

@[simp] theorem lit_one : lit (1 : R) = univ := by simp [lit,point_surj.range_eq]

@[simp] theorem lit_zero : lit (0 : R) = ∅ := by simp [lit]


theorem lit_le (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    lit a ⊆ lit b ↔ a*b = a := by
  rw [← inter_eq_left, ← lit_mul ha hb]
  exact ⟨lit_ext (ha.mul hb) ha, congrArg lit⟩

theorem lit_exists {C : Set (Face R)} (hc : IsClopen C) :
    ∃ a, IsIdempotentElem a ∧ lit a = C := by
  obtain ⟨a,h,e⟩ := PrimeSpectrum.isClopen_iff.mp (hc.preimage point_cont)
  refine ⟨a,h, ?_⟩
  change point '' (basicOpen a : Set _) = C
  rw [← e, image_preimage_eq _ point_surj]

variable [MetricSpace R] [IsTopologicalRing R] [Debit R] [CompleteSpace R]

/-- Net convergence permits taking joins of gate elements. -/
theorem absorbing {ι : Type*} {F : Filter ι} [F.NeBot] (u : ι → R)
    (h : ∀ i, ∀ᶠ j in F, u i * u j = u i) :
    ∃ e, IsIdempotentElem e ∧ Tendsto u F (𝓝 e) ∧ ∀ i, u i * e = u i := by
  let e := (F.map u).lim
  have t : Tendsto u F (𝓝 e) := (absorbing_cauchy u
    (fun i => (h i).mono fun _ a => ⟨a,(mul_comm ..).trans a⟩)).le_nhds_lim
  have eq i : u i * e = u i := tendsto_nhds_unique_of_eventuallyEq (t.const_mul _)
    tendsto_const_nhds (h i)
  exact ⟨e,tendsto_nhds_unique_of_eventuallyEq (t.mul_const _) t (.of_forall eq), t,eq⟩


/-- Complete contexts have extremally disconnected Hausdorff spectrum. -/
theorem face_ed : ExtremallyDisconnected (Face R) where
  open_closure U ho := by
    let I := {C : Set (Face R) // IsClosed C ∧ C ⊆ U}
    have : Nonempty I := ⟨⟨∅,isClosed_empty,empty_subset _⟩⟩
    have : IsDirectedOrder I := by
      refine ⟨?_⟩
      intro C D
      exact ⟨⟨C.val ∪ D.val, C.property.1.union D.property.1,
        union_subset C.property.2 D.property.2⟩,subset_union_left,subset_union_right⟩
    choose g off inside using fun i : I => gate point_cont ho.isClosed_compl i.property.1
      (disjoint_compl_left.mono_right i.property.2)
    have law (i : I) : ∀ᶠ j in atTop, g i * g j = g i := by
      let C : I := ⟨point '' {p | Dark p (g i)}ᶜ,
        ((isOpen_dark _).isClosed_compl.isCompact.image point_cont).isClosed,
        by rintro _ ⟨p,hp,rfl⟩; by_contra h; exact hp (off i p h)⟩
      filter_upwards [eventually_ge_atTop C] with j hj
      have z : g i * (1-g j) = 0 := mul_zero_of_dark fun p =>
        or_iff_not_imp_left.mpr fun h => inside j p (hj ⟨p,h,rfl⟩)
      exact (sub_eq_zero.mp (by simpa [mul_sub] using z)).symm
    obtain ⟨e,he,lim,abs⟩ := absorbing g law

    obtain ⟨clp,sp⟩ := lit_spec he
    suffices closure U = lit e from this ▸ clp.isOpen
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ clp.isClosed
      intro x hx
      obtain ⟨p,rfl⟩ := point_surj x
      let i : I := ⟨{point p},isClosed_singleton,singleton_subset_iff.mpr hx⟩
      refine (sp p).mpr fun h => (inside i p rfl).notMem ?_
      rw [← abs i]
      exact Ideal.mul_mem_left _ _ h
    · intro x hx
      obtain ⟨p,rfl⟩ := point_surj x
      by_contra h
      obtain ⟨a,n,d⟩ := gate point_cont isClosed_closure isClosed_singleton
        (disjoint_singleton_right.mpr h)
      have z : a*e = 0 := tendsto_nhds_unique_of_eventuallyEq (lim.const_mul _)
        tendsto_const_nhds (.of_forall fun i => mul_zero_of_dark fun q => by
          by_cases hu : point q ∈ U
          · exact .inl (n q (subset_closure hu))
          exact .inr (off i q hu))
      exact p.isPrime.mul_notMem (d p rfl).notMem ((sp p).mp hx) (by rw [z]; exact Ideal.zero_mem _)

theorem absorbing_lub {ι : Type*} {F : Filter ι} [F.NeBot] {u : ι → R}
    (hu : ∀ i, IsIdempotentElem (u i)) (ha : IsIdempotentElem a)
    (h : ∀ i, ∀ᶠ j in F, u i * u j = u i)
    (up : ∀ i, lit (u i) ⊆ lit a)
    (least : ∀ b, IsIdempotentElem b → (∀ i, lit (u i) ⊆ lit b) → lit a ⊆ lit b) :
    Tendsto u F (𝓝 a) := by
  obtain ⟨e,he,l,abs⟩ := absorbing u h
  have le := least e he (fun i => (lit_le (hu i) he).mpr (abs i))
  have ge : lit e ⊆ lit a := (lit_le he ha).mpr (tendsto_nhds_unique_of_eventuallyEq
    (l.mul_const _) l (.of_forall fun i => (lit_le (hu i) ha).mp (up i)))
  exact (lit_ext ha he (le.antisymm ge)) ▸ l

end OAI.NumberTheory.Langlands.FundamentalCurve.Sample
