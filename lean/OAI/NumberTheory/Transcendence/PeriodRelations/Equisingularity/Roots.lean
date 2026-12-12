module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity.Interpolation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Topology.UnitInterval

/-!
# Moving roots

* Ordered roots form proper open families at fixed degree.
* Barrier lemma: if coefficients move with small relative error, a
  continuous choice of a root can move with only small relative error on
  a connected set.
* Vertical interpolation. Apply the barrier to an auxiliary polynomial
  whose roots include all **differences** of roots. Thus over a path
  (ordered roots chosen in the same connected component), root
  displacements are Lipschitz small. We can interpolate, even in families
  of paths, thus transporting polynomial values with small relative error.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity

open Polynomial Set Filter Topology Metric
open scoped unitInterval

private theorem eval_sum {p : ℂ[X]} {n : ℕ} (h : p.natDegree < n) (z : ℂ) :
    p.eval z = ∑ i : Fin n, p.coeff i * z ^ (i : ℕ) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' p h, ← Fin.sum_univ_eq_sum_range]
  simp [Polynomial.eval_finsetSum]

private lemma barrier (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin n → ℂ, a ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ b : Fin n → ℂ,
        (∀ i, Rel δ (a i) (b i)) →
        ∀ z : ℂ, (∑ i : Fin n, b i * z ^ (i : ℕ)) = 0 → dist z 1 ≠ r := by
  let S (r : Ioo (0 : ℝ) ε) := sphere (1 : ℂ) r
  let K (r : Ioo (0 : ℝ) ε) := {p : (Fin n → ℂ) × S r |
    (∑ i, p.1 i * p.2.val ^ (i : ℕ)) = 0}
  let c r := (Prod.fst '' K r)ᶜ
  have op (r) : IsOpen (c r) := by
    have k : IsClosed (K r) := isClosed_eq (by fun_prop) continuous_const
    let : CompactSpace (S r) := isCompact_iff_compactSpace.mp (isCompact_sphere ..)
    exact (isProperMap_fst_of_compactSpace.isClosedMap _ k).isOpen_compl
  have cov : sphere (0 : Fin n → ℂ) 1 ⊆ ⋃ r, c r := by
    intro a ha
    obtain ⟨p,rfl⟩ := (degreeLTEquiv ℂ n).surjective a
    have hp : p.val ≠ 0 := fun h => by
      rw [show p = 0 from Subtype.ext h] at ha
      simp at ha
    have hd : p.val.natDegree < n := by
      have h := mem_degreeLT.mp p.property
      rw [degree_eq_natDegree hp] at h
      exact WithBot.coe_lt_coe.mp h
    obtain ⟨r,rp,hr⟩ := not_subset.mp (fun h => Ioo_infinite he
      (((finite_setOfPred_isRoot hp).image (fun z => dist z 1)).subset h))
    apply mem_iUnion.mpr
    refine ⟨⟨r,rp⟩, ?_⟩
    rintro ⟨⟨a,z⟩,e,h⟩
    change a = _ at h
    subst a
    exact hr ⟨z.val, (eval_sum hd z.val).trans e, z.property⟩
  obtain ⟨d,hd,h⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere ..) op cov
  refine ⟨d/2, by positivity, fun a ha => ?_⟩
  let s := (‖a‖ : ℂ)⁻¹
  have nrm : ‖s • a‖ = 1 := by simp [s, norm_smul, ha]
  obtain ⟨r,hb⟩ := h (s • a) (by simpa)
  refine ⟨r, r.property.1, r.property.2, fun b rel z hz eq => ?_⟩
  have lt : dist (s • b) (s • a) ≤ d/2 := by
    refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    have hr : Rel (d/2) ((s • a) i) ((s • b) i) := by
      simpa only [Pi.smul_apply, smul_eq_mul, mul_comm s] using (rel i).mul_right s
    rw [dist_eq_norm]
    exact hr.trans (mul_le_of_le_one_right (by positivity) ((norm_le_pi_norm _ i).trans_eq nrm))
  refine hb (show s • b ∈ ball _ d from lt.trans_lt (half_lt_self hd))
    ⟨⟨_,⟨z,eq⟩⟩, ?_, rfl⟩
  change ∑ i : Fin n, (s * b i) * z ^ (i : ℕ) = 0
  simp_rw [mul_assoc, ← Finset.mul_sum, hz, mul_zero]

private def Tracks (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ {T : Type} [TopologicalSpace T] (p : T → ℂ[X]) (s : T),
    p s ≠ 0 → (∀ t, (p t).natDegree < n) →
    (∀ t i, Rel δ ((p s).coeff i) ((p t).coeff i)) →
    ∀ x : T → ℂ, Continuous x → (∀ t, (p t).IsRoot (x t)) →
      ∀ t ∈ connectedComponent s, Rel ε (x s) (x t)

private lemma tracks (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Tracks n ε δ := by
  obtain ⟨δ,hδ,h⟩ := barrier n (min ε 1) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro T _ p s nz deg rel x c root t ht
  have key (u v : T) (hu : u ∈ connectedComponent s) (hv : v ∈ connectedComponent s)
      (ne : x u ≠ 0) : ‖x v - x u‖ < min ε 1 * ‖x u‖ := by
    let b w (i : Fin n) := (p w).coeff i * x u ^ (i : ℕ)
    have bn : b s ≠ 0 := fun hz =>
      mul_ne_zero (leadingCoeff_ne_zero.mpr nz) (pow_ne_zero _ ne)
        (congrFun hz (⟨_,deg s⟩ : Fin n))
    obtain ⟨r,pos,lt,gap⟩ := h _ bn
    let f w := dist (x w / x u) 1
    have sm : f v < r := by
      by_contra! big
      obtain ⟨w, _, eq⟩ := isPreconnected_connectedComponent.intermediate_value hu hv
        (f := f) ((c.div_const _).dist continuous_const).continuousOn
        (show r ∈ _ from ⟨by simpa [f,ne] using pos.le, big⟩)
      refine gap (b w) (fun i => (rel w i).mul_right _) _ ?_ eq
      simp only [b, mul_assoc, ← mul_pow, show x u * (x w / x u) = x w by field_simp]
      rw [← eval_sum (deg w)]
      exact root w
    dsimp [f] at sm
    rw [dist_eq_norm, div_sub_one ne, norm_div] at sm
    exact (div_lt_iff₀ (norm_pos_iff.mpr ne)).mp (sm.trans lt)
  by_cases hs : x s = 0
  · by_cases hz : x t = 0
    · rw [hz, hs]
      exact Rel.zero _
    · have h' := key t s ht mem_connectedComponent hz
      rw [hs, zero_sub, norm_neg] at h'
      exact (h'.not_ge (mul_le_of_le_one_left (norm_nonneg _) (min_le_right ..))).elim
  exact Rel.mono (key s t mem_connectedComponent ht hs).le (min_le_left ..)

/-- A continuous polynomial family of fixed degree. -/
structure Vertical (T : Type) [TopologicalSpace T] (n : ℕ) where
  p : T → ℂ[X]
  ne : ∀ t, p t ≠ 0
  deg : ∀ t, (p t).natDegree = n
  cont : ∀ i, Continuous fun t => (p t).coeff i

namespace Vertical

variable {T : Type} [TopologicalSpace T] {n : ℕ} (P : Vertical T n)

lemma lead : Continuous (fun t => (P.p t).leadingCoeff) := by
  unfold leadingCoeff
  simp_rw [P.deg]
  exact P.cont _

lemma eval (z : ℂ) : Continuous (fun t => (P.p t).eval z) := by
  simp_rw [fun t => eval_sum (n := n+1) (p := P.p t) (by rw [P.deg]; exact Nat.lt_succ_self _)]
  exact continuous_finsetSum _ (fun i _ => (P.cont i).mul continuous_const)

def Ordered (t : T) (a : Fin n → ℂ) : Prop :=
  ∀ z, (P.p t).eval z = (P.p t).leadingCoeff * ∏ i, (z - a i)

lemma ordered_iff (t a) :
    P.Ordered t a ↔ (P.p t).roots = Finset.univ.val.map a := by
  constructor
  · intro h
    have eq : P.p t = C (P.p t).leadingCoeff * ∏ i, (X - C (a i)) := by
      apply Polynomial.funext
      intro z
      simpa [Polynomial.eval_prod] using h z
    nth_rw 1 [eq]
    rw [roots_C_mul _ (leadingCoeff_ne_zero.mpr (P.ne t))]
    simpa only [Multiset.map_map] using! roots_multiset_prod_X_sub_C (Finset.univ.val.map a)
  · intro h z
    have eq := (IsAlgClosed.splits (P.p t)).eq_prod_roots
    rw [h, Multiset.map_map] at eq
    change P.p t = C _ * ∏ i, (X - C (a i)) at eq
    conv_lhs => rw [eq]
    simp [Polynomial.eval_prod]

lemma exists_order (t) : ∃ a, P.Ordered t a := by
  simp_rw [P.ordered_iff]
  have card : (P.p t).roots.card = n :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (P.deg t)
  generalize (P.p t).roots = s at *
  induction s using Quotient.inductionOn with
  | _ l =>
    change l.length = n at card
    subst n
    refine ⟨l.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get]
    rfl

lemma reindex {t a b} (ha : P.Ordered t a) (hb : P.Ordered t b) :
    ∃ e : Equiv.Perm (Fin n), b = a ∘ e := by
  classical
  have count (x : ℂ) (f : Fin n → ℂ) (h : P.Ordered t f) :
      Fintype.card {i // f i = x} = (P.p t).roots.count x := by
    rw [(P.ordered_iff ..).mp h, Multiset.count_map, Fintype.card_subtype]
    simp_rw [eq_comm (a := x)]
    rfl
  let e (x) := Fintype.equivOfCardEq ((count x b hb).trans (count x a ha).symm)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

lemma shift {t a} (ha : P.Ordered t a) (e : Equiv.Perm (Fin n)) :
    P.Ordered t (a ∘ e) := by
  intro z
  simpa only [Function.comp_apply, Equiv.prod_comp e (fun i => z - a i)] using ha z

lemma root {t a} (ha : P.Ordered t a) (i) : (P.p t).IsRoot (a i) := by
  rw [← mem_roots (P.ne t), (P.ordered_iff ..).mp ha]
  exact Multiset.mem_map.mpr ⟨_, Finset.mem_univ i, rfl⟩

lemma bound : Continuous (fun t => ((P.p t).cauchyBound : ℝ)) := by
  apply NNReal.continuous_coe.comp
  unfold cauchyBound
  simp_rw [P.deg]
  refine ((Continuous.finset_sup_apply (fun i _ => (P.cont i).nnnorm)).div P.lead.nnnorm
    (fun t => nnnorm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr (P.ne t)))).add continuous_const

def pull {S : Type} [TopologicalSpace S] (f : S → T) (c : Continuous f) : Vertical S n :=
  ⟨P.p ∘ f, fun _ => P.ne _, fun _ => P.deg _, fun i => (P.cont i).comp c⟩

end Vertical

namespace Fibers

variable {ι T : Type} {n : ι → ℕ} [TopologicalSpace T]
  (P : ∀ i, Vertical T (n i))

abbrev Labels (n : ι → ℕ) := Σ i, Fin (n i)

def Order (t : T) (a : Labels n → ℂ) : Prop :=
  ∀ i, (P i).Ordered t (fun j => a ⟨i,j⟩)

def graph : Set (T × (Labels n → ℂ)) := {x | Order P x.1 x.2}

lemma closed : IsClosed (graph P) := by
  unfold graph Order Vertical.Ordered
  simp_rw [ofPred_forall]
  refine isClosed_iInter (fun i => isClosed_iInter fun z => ?_)
  exact isClosed_eq (((P i).eval z).comp continuous_fst)
    (((P i).lead.comp continuous_fst).mul (by fun_prop))

def proj (x : graph P) := x.val.1

lemma onto : Function.Surjective (proj P) := by
  intro t
  choose a ha using fun i => (P i).exists_order t
  exact ⟨⟨(t, Sigma.uncurry a), ha⟩, rfl⟩

lemma proper : IsProperMap (proj P) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_subtype_val.fst, ?_⟩
  intro U t h
  have one (l : Labels n) :
      ∃ z, Tendsto (fun x : graph P => x.val.2 l) U (𝓝 z) := by
    rcases l with ⟨i,j⟩
    obtain ⟨C,hC⟩ := exists_gt ((P i).p t).cauchyBound.val
    let f (x : graph P) := x.val.2 ⟨i,j⟩
    have ev : ∀ᶠ x : graph P in (U : Filter _), f x ∈ closedBall (0 : ℂ) C := by
      filter_upwards [h.eventually ((P i).bound.continuousAt.eventually (gt_mem_nhds hC))]
        with x hx
      rw [mem_closedBall, dist_zero_right]
      exact le_trans (NNReal.coe_le_coe.mpr ((P i).root (x.property i) j
        |>.norm_lt_cauchyBound ((P i).ne _)).le) (le_of_lt hx)
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds
      (U.map f) (le_principal_iff.mpr ev)
    exact ⟨z,hz⟩
  choose a ha using one
  have cv : Tendsto (fun x : graph P => x.val) U (𝓝 (t,a)) :=
    h.prodMk_nhds (tendsto_pi_nhds.mpr ha)
  have mem := (closed P).mem_of_tendsto cv (Eventually.of_forall fun x => x.property)
  exact ⟨⟨_, mem⟩,rfl,tendsto_id'.mp (tendsto_subtype_rng.mpr cv)⟩

lemma reindex {s t a b} (ha : Order P s a) (hb : Order P t b) (e : s = t) :
    ∃ g : ∀ i, Equiv.Perm (Fin (n i)), b = a ∘ Equiv.sigmaCongrRight g := by
  subst t
  choose g hg using fun i => (P i).reindex (ha i) (hb i)
  exact ⟨g, funext fun ⟨i,j⟩ => congrFun (hg i) j⟩

lemma op : IsOpenMap (proj P) := by
  have q := (proper P).isClosedMap.isQuotientMap (proper P).continuous (onto P)
  intro s hs
  refine q.isOpen_preimage.mp (isOpen_iff_mem_nhds.mpr ?_)
  rintro x ⟨y,hy,e⟩
  obtain ⟨g,hg⟩ := reindex P x.property y.property e.symm
  let f (x : graph P) : graph P :=
    ⟨⟨x.val.1,x.val.2 ∘ Equiv.sigmaCongrRight g⟩, fun i => (P i).shift (x.property i) (g i)⟩
  have c : Continuous f := by
    unfold f
    refine Continuous.subtype_mk (continuous_subtype_val.fst.prodMk (continuous_pi ?_)) _
    intro i
    exact (continuous_apply _).comp continuous_subtype_val.snd
  have hx : f x ∈ s := (show y = f x from Subtype.ext (Prod.ext e hg)) ▸ hy
  filter_upwards [(hs.preimage c).mem_nhds hx] with z hz
  exact ⟨f z,hz,rfl⟩

lemma component [CompactSpace T] [T2Space T] [PreconnectedSpace T] (x : graph P) (t : T) :
    ((proj P ⁻¹' {t}) ∩ connectedComponent x).Nonempty := by
  let : CompactSpace (graph P) := ⟨(proper P).isCompact_preimage isCompact_univ⟩
  rw [connectedComponent_eq_iInter_isClopen]
  refine ((proper P).isCompact_preimage isCompact_singleton).inter_iInter_nonempty _
    (fun i => i.property.1.isClosed) ?_
  intro u
  let S := ⋂ i ∈ u, i.val
  have cl : IsClopen S := isClopen_biInter_finset (fun i _ => i.property.1)
  have xs : x ∈ S := mem_iInter₂.mpr (fun i _ => i.property.2)
  have e : proj P '' S = univ :=
    IsClopen.eq_univ ⟨(proper P).isClosedMap _ cl.isClosed, op P _ cl.isOpen⟩
      ⟨_,x,xs,rfl⟩
  obtain ⟨y,ys,yt⟩ := e.symm.subset (mem_univ t)
  exact ⟨y,yt,ys⟩

end Fibers

/-- A reference point for each t, with path from the reference along which
the reference is fixed. -/
structure Start (T : Type) [TopologicalSpace T] where
  src : T → T
  continuous : Continuous src
  path (t : T) : ∃ f : I → T, Continuous f ∧ f 0 = src t ∧ f 1 = t ∧
    ∀ u, src (f u) = src t

lemma Start.idem {T : Type} [TopologicalSpace T] (s : Start T) (t : T) :
    s.src (s.src t) = s.src t := by
  obtain ⟨f,-,e,-,h⟩ := s.path t
  exact (congrArg _ e).symm.trans (h 0)

def Start.prod {T : Type} [TopologicalSpace T] (s : Start T) (X : Type) [TopologicalSpace X] :
    Start (T × X) where
  src t := (s.src t.1, t.2)
  continuous := (s.continuous.comp continuous_fst).prodMk continuous_snd
  path t := by
    obtain ⟨f,c,e,g,h⟩ := s.path t.1
    exact ⟨fun u => (f u, t.2), c.prodMk continuous_const, Prod.ext e rfl, Prod.ext g rfl,
      fun u => Prod.ext (h u) rfl⟩

open Fibers

private lemma find_match {k : ℕ} {r δ : ℝ} (tr : Tracks k r δ)
    {ι T : Type} [TopologicalSpace T] {n : ι → ℕ} (s : Start T)
    (P : ∀ i, Vertical T (n i)) (q : T → ℂ[X])
    (nz : ∀ t, q t ≠ 0)
    (deg : ∀ t, (q t).natDegree < k)
    (gap : ∀ t i, Rel δ ((q (s.src t)).coeff i) ((q t).coeff i))
    (roots : ∀ t i j x y, ((P i).p t).IsRoot x → ((P j).p t).IsRoot y → (q t).IsRoot (x-y))
    (t : T) :
    ∃ a b, Order P (s.src t) a ∧ Order P t b ∧ Matches r a b := by
  obtain ⟨f,c,f0,f1,h⟩ := s.path t
  let P' i := (P i).pull f c
  obtain ⟨x,ex⟩ := onto P' 0
  obtain ⟨y,ey,hy⟩ := component P' x 1
  let g (z : graph P') := f (proj _ z)
  have gx : g x = s.src t := (congrArg _ ex).trans f0
  have gy : g y = t := (congrArg _ ey).trans f1
  have ord (z : graph P') : Order P (g z) z.val.2 := z.property
  refine ⟨_,_, gx ▸ ord x, gy ▸ ord y, ?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩
  refine tr (fun z => q (g z)) x (nz _) (fun _ => deg _) ?_
    (fun z => z.val.2 ⟨i,u⟩ - z.val.2 ⟨j,v⟩) (by fun_prop)
    (fun z => roots _ i j _ _ ((P i).root (ord z i) _) ((P j).root (ord z j) _)) y hy
  intro z m
  simpa only [gx, show s.src (g z) = _ from h _] using gap (g z) m

/-- For continuous families of vertical polynomials and a moving
parameter, we can move the vertical variable and preserve all values with
small relative error. Requires small relative variation of leading
coefficients and of coefficients of an auxiliary polynomial vanishing
on root differences. -/
theorem vertical_motion {ι : Type} [Fintype ι] (n : ι → ℕ) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : Type} [TopologicalSpace T] (s : Start T)
      (P : ∀ i, Vertical T (n i)) (q : T → ℂ[X]),
      (∀ t i, Rel δ ((P i).p (s.src t)).leadingCoeff ((P i).p t).leadingCoeff) →
      (∀ t, q t ≠ 0) → (∀ t, (q t).natDegree < k) →
      (∀ t i, Rel δ ((q (s.src t)).coeff i) ((q t).coeff i)) →
      (∀ t i j x y, ((P i).p t).IsRoot x → ((P j).p t).IsRoot y → (q t).IsRoot (x-y)) →
      ∃ m : Motion T ℂ,
        (∀ t i z, Rel ε (((P i).p (s.src t)).eval z) (((P i).p t).eval (m.e t z))) ∧
        (∀ t, (∀ i, (P i).p t = (P i).p (s.src t)) → ∀ z, m.e t z = z) := by
  choose d pos hd using fun i => Rel.prod_control (Option (Fin (n i))) he
  obtain ⟨c,hc,le⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ d i :=
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (eventually_all.mpr (fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (pos i))))).exists
  obtain ⟨r,hr,rules⟩ := interpolate (Labels n) c hc
  obtain ⟨δ,hδ,tr⟩ := tracks k r hr
  refine ⟨min c δ, by positivity, ?_⟩
  intro T _ s P q lead nz deg gap roots
  let A i := (P i).pull s.src s.continuous
  let B i := (P i).pull (proj A) (proper A).continuous
  let p := proj A ∘ proj B
  let a (x : graph B) := (proj B x).val.2
  let b (x : graph B) := x.val.2
  have src (x) : Order P (s.src (p x)) (a x) := (proj B x).property
  have tgt (x) : Order P (p x) (b x) := x.property
  have avail (t) : ∃ x, p x = t ∧ Matches r (a x) (b x) := by
    obtain ⟨u,v,hu,hv,e⟩ := find_match tr s P q nz deg
      (fun _ _ => (gap _ _).mono (min_le_right ..)) roots t
    exact ⟨⟨(⟨(t,u),hu⟩,v),hv⟩,rfl,e⟩
  obtain ⟨m,move,still⟩ := rules p ((proper A).comp (proper B)) a b
    ((continuous_subtype_val.snd).comp (proper B).continuous) continuous_subtype_val.snd
    (by
      intro x y e
      obtain ⟨_,h⟩ := reindex P (src x) (src y) (congrArg _ e)
      obtain ⟨_,g⟩ := reindex P (tgt x) (tgt y) e
      exact ⟨_,_,h,g⟩) avail
  refine ⟨m, ?_, ?_⟩
  · intro t i z
    obtain ⟨x,rfl,hx⟩ := avail t
    rw [src x i z, tgt x i _]
    let f (o : Option (Fin (n i))) := o.elim ((P i).p (s.src (p x))).leadingCoeff
      (fun j => z - a x ⟨i,j⟩)
    let g (o : Option (Fin (n i))) := o.elim ((P i).p (p x)).leadingCoeff
      (fun j => m.e (p x) z - b x ⟨i,j⟩)
    have H (o) : Rel (d i) (f o) (g o) := by
      cases o with
      | none => exact (lead _ i).mono ((min_le_left ..).trans (le i))
      | some j => exact (move x hx ⟨i,j⟩ z).mono (le i)
    have h := hd i f g H
    rw [Fintype.prod_option, Fintype.prod_option] at h
    exact h
  · intro t ht
    obtain ⟨⟨⟨t,u⟩,hu⟩,rfl⟩ := onto P t
    dsimp [proj] at ht
    have hv : Order P (s.src t) u := fun i z => by rw [← ht]; exact hu i z
    exact still ⟨(⟨(t,u),hv⟩,u), hu⟩ rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity
