module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sample.Dial

/-!
# Exchangeable projections and their union
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sample
open PrimeSpectrum

variable {R S : Type} [CommRing R] [CommRing S]
variable {ι : Type}

/-- Finite joins, as an approximation net. -/
def someHit (a : ι → R) (s : Finset ι) : R := 1 - ∏ i ∈ s, (1-a i)

variable {a : ι → R}

theorem someHit_map (f : R →+* S) (a : ι → R) (s : Finset ι) :
    f (someHit a s) = someHit (fun i => f (a i)) s := by simp [someHit]

private theorem idem_prod (h : ∀ i, IsIdempotentElem (a i)) (s : Finset ι) :
    IsIdempotentElem (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (h _).mul ih

theorem someHit_idem (h : ∀ i, IsIdempotentElem (a i)) (s : Finset ι) :
    IsIdempotentElem (someHit a s) :=
  (idem_prod (fun i => (h i).one_sub) s).one_sub

theorem lit_someHit (h : ∀ i, IsIdempotentElem (a i)) (s : Finset ι) (x) :
    x ∈ lit (someHit a s) ↔ ∃ i ∈ s, x ∈ lit (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [someHit]
  | @insert i s hi ih =>
      rw [show someHit a (insert i s) = 1-((1-a i)*(1-someHit a s)) by simp [someHit,hi]]
      have u := h i
      have v := someHit_idem h s
      rw [lit_sub (u.one_sub.mul v.one_sub), lit_mul u.one_sub v.one_sub, lit_sub u, lit_sub v]
      simp only [compl_inter, compl_compl, mem_union, ih]
      simp

theorem someHit_le (h : ∀ i, IsIdempotentElem (a i)) {s t} (le : s ≤ t) :
    lit (someHit a s) ⊆ lit (someHit a t) := by
  intro x
  rw [lit_someHit h, lit_someHit h]
  exact fun ⟨i,m,p⟩ => ⟨i,le m,p⟩


section
variable [MetricSpace R] [Debit R]

theorem cauchy_someHit (h : ∀ i, IsIdempotentElem (a i)) : CauchySeq (someHit a) :=
  absorbing_cauchy _ fun _ => (eventually_ge_atTop _).mono fun _ le =>
    have e := (lit_le (someHit_idem h _) (someHit_idem h _)).mp (someHit_le h le)
    ⟨e,(mul_comm ..).trans e⟩

private theorem gap {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : lit a ⊆ lit b) :
    dist b a = dist b 0 - dist a 0 := by
  apply le_antisymm _ (sub_le_iff_le_add.mpr (dist_triangle ..))
  have t := (lit_le ha hb).mp h
  have v := (mul_comm ..).trans t
  rw [← Debit.sub, le_sub_iff_add_le]
  exact Debit.split b (by rw [sub_mul,hb.eq,t]) v (by rw [sub_mul,v,ha.eq,sub_self])


/-- An exchange moves finite union approximants negligibly in the limit. -/
theorem someHit_shift (h : ∀ i, IsIdempotentElem (a i)) (f : R →+* R) (hf : Isometry f)
    (hh : ∀ i, ∃ j, f (a i) = a j) :
    Tendsto (fun s => dist (someHit a s) (f (someHit a s))) atTop (𝓝 0) := by
  classical
  choose j eq using hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v,hv,b⟩ := (Metric.cauchy_iff.mp (cauchy_someHit h)).2 _ (half_pos hε)
  obtain ⟨s,hs⟩ := eventually_atTop.1 (show ∀ᶠ t in atTop, someHit a t ∈ v from hv)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  let u := t ∪ t.image j
  have tu : t ≤ u := Finset.subset_union_left
  have fu : lit (f (someHit a t)) ⊆ lit (someHit a u) := by
    intro x
    rw [someHit_map, lit_someHit (fun i => (h i).map f), lit_someHit h]
    exact fun ⟨i,m,p⟩ => ⟨j i,Finset.mem_union_right _ (Finset.mem_image_of_mem _ m),
      (eq i) ▸ p⟩
  refine (dist_triangle _ (someHit a u) _).trans_lt ?_
  have m := b _ (hs u (ht.trans tu)) _ (hs t ht)
  rw [dist_comm (someHit a t),gap ((someHit_idem h _).map f) (someHit_idem h _) fu,
    show dist (f (someHit a t)) 0 = dist (someHit a t) 0 by simpa using hf.dist_eq (someHit a t) 0]
  rw [← gap (someHit_idem h _) (someHit_idem h _) (someHit_le h tu)]
  exact (add_lt_add m m).trans_eq (add_halves ε)

end

section

variable [TopologicalSpace R] [ContinuousMul R] [T2Space R] {x y : R}

theorem limit_idem (h : ∀ i, IsIdempotentElem (a i))
    (l : Tendsto (someHit a) atTop (𝓝 x)) : IsIdempotentElem x :=
  tendsto_nhds_unique_of_eventuallyEq (l.mul l) l (.of_forall (someHit_idem h))

theorem limit_up (h : ∀ i, IsIdempotentElem (a i))
    (l : Tendsto (someHit a) atTop (𝓝 x)) (i) :
    lit (a i) ⊆ lit x := by
  refine (lit_le (h _) (limit_idem h l)).mpr (tendsto_nhds_unique_of_eventuallyEq
    (l.const_mul _) tendsto_const_nhds ?_)
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
  exact (lit_le (h _) (someHit_idem h _)).mp fun z m => (lit_someHit h _ _).mpr
    ⟨i,hs (Finset.mem_singleton_self i),m⟩

theorem limit_le (h : ∀ i, IsIdempotentElem (a i))
    (l : Tendsto (someHit a) atTop (𝓝 x)) (hy : IsIdempotentElem y) (up : ∀ i, lit (a i) ⊆ lit y) :
    lit x ⊆ lit y :=
  (lit_le (limit_idem h l) hy).mpr (tendsto_nhds_unique_of_eventuallyEq (l.mul_const _) l
    (.of_forall fun _ => (lit_le (someHit_idem h _) hy).mp fun _ m =>
      (lit_someHit h _ _ |>.mp m).elim fun _ k => up _ k.2))


/-- Overlap with any clopen test has to come from some index. -/
theorem limit_test (h : ∀ i, IsIdempotentElem (a i))
    (l : Tendsto (someHit a) atTop (𝓝 x)) {p} (hp : p ∈ basicOpen x)
    {C : Set (PrimeSpectrum R)} (hc : IsClopen C) (pc : p ∈ C) :
    ∃ i, ∃ q ∈ C, q ∈ basicOpen (a i) := by
  by_contra! hn
  obtain ⟨e,id,eq⟩ := PrimeSpectrum.isClopen_iff.mp hc.compl
  have up i : lit (a i) ⊆ lit e := by
    intro z
    obtain ⟨q,rfl⟩ := point_surj z
    rw [(lit_spec (h i)).2, (lit_spec id).2]
    exact fun m => show q ∈ (basicOpen e : Set _) from eq ▸
      (show q ∈ Cᶜ from fun qc => hn i q qc m)
  have m := limit_le h l id up (((lit_spec (limit_idem h l)).2 p).mpr hp)
  exact (show p ∈ Cᶜ from eq ▸ ((lit_spec id).2 p).mp m) pc

end


/-! Independent factors. -/

variable {T : Type} [CommRing T]

theorem pair_dense (f : R →+* T) (g : S →+* T)
    (indep : ∀ a b, a ≠ 0 → b ≠ 0 → f a * g b ≠ 0) :
    DenseRange (fun p : PrimeSpectrum T => (comap f p, comap g p)) := by
  apply dense_iff_inter_open.mpr
  rintro U o ⟨⟨p,q⟩,h⟩
  obtain ⟨u,v,ou,ov,pu,qv,s⟩ := isOpen_prod_iff.mp o p q h
  obtain ⟨_,⟨a,rfl⟩,pa,sa⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open pu ou
  obtain ⟨_,⟨b,rfl⟩,qb,sb⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open qv ov
  have nz : basicOpen (f a * g b) ≠ ⊥ := by
    intro e
    obtain ⟨n,e⟩ := (basicOpen_eq_bot_iff _).mp e
    rw [mul_pow, ← map_pow, ← map_pow] at e
    exact indep _ _ (fun z => p.asIdeal.primeCompl.pow_mem pa n (by rw [z]; exact Ideal.zero_mem _))
      (fun z => q.asIdeal.primeCompl.pow_mem qb n (by rw [z]; exact Ideal.zero_mem _)) e
  obtain ⟨r,m⟩ : ∃ r, r ∈ basicOpen (f a * g b) := by
    by_contra! hn
    exact nz (le_bot_iff.mp fun r h => hn r h)
  rw [basicOpen_mul] at m
  exact ⟨_,s (a := (comap f r, comap g r)) ⟨sa m.1,sb m.2⟩,r,rfl⟩


theorem pair_choose (f : R →+* T) (g : S →+* T)
    (indep : ∀ a b, a ≠ 0 → b ≠ 0 → f a * g b ≠ 0)
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {e : PrimeSpectrum T → Y} (he : Continuous e)
    [ExtremallyDisconnected (Face R)] (x : Face S) :
    ∃ h : Face R → Y, Continuous h ∧
      ∀ z, ∃ p, point (comap f p) = z ∧ point (comap g p) = x ∧ e p = h z := by
  obtain ⟨π,c,hπ⟩ := face_lift ((point_cont.comp (continuous_comap f)).prodMk
    (point_cont.comp (continuous_comap g)))
  have dense : DenseRange (π ∘ point) := by
    rw [show π ∘ point = Prod.map point point ∘
      (fun p : PrimeSpectrum T => (comap f p, comap g p)) from funext hπ]
    exact (point_surj.denseRange.prodMap point_surj.denseRange).comp
      (pair_dense f g indep) (point_cont.prodMap point_cont)
  have surj : Function.Surjective π := fun _ =>
    closure_minimal (range_comp_subset_range ..) (isCompact_range c).isClosed (dense _)
  obtain ⟨h,ch,hπh⟩ := CompactT2.ExtremallyDisconnected.projective
    (continuous_id.prodMk (continuous_const (y := x))) c surj
  obtain ⟨e',ce,w⟩ := face_lift he
  refine ⟨_,ce.comp ch,fun z => ?_⟩
  obtain ⟨p,hp⟩ := point_surj (h z)
  have m := (hπ p).symm.trans ((congrArg _ hp).trans (congrFun hπh z))
  exact ⟨p,congrArg Prod.fst m,congrArg Prod.snd m,(w p).symm.trans (congrArg _ hp)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sample
