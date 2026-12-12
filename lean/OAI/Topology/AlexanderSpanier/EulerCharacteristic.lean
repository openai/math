import Mathlib.Topology.MetricSpace.Kuratowski
import Mathlib.Topology.TietzeExtension
import OAI.Topology.AlexanderSpanier.RelativeEuler

/-!
Homotopy invariance and finiteness of Alexander–Spanier cohomology for compact spaces with the
neighborhood extension property.
-/

namespace OAI.Topology.AlexanderSpanier.Euler

noncomputable section

open Set Filter _root_.Topology
open AlexanderSpanier
open scoped unitInterval

/-- Linear generalized limit. -/
private theorem exists_linear_limit {ι : Type} (l : Filter ι) [l.NeBot] :
    ∃ f : (ι → ℚ) →ₗ[ℚ] ℚ, ∀ (u : ι → ℚ) (x : ℚ), (∀ᶠ i in l, u i = x) → f u = x := by
  let K : Submodule ℚ (ι → ℚ) :=
    { carrier := {u | ∀ᶠ i in l, u i = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := fun h k =>
        (Eventually.and h k).mono fun _ b => (congrArg₂ (· + ·) b.1 b.2).trans (zero_add _)
      smul_mem' := fun r _ h =>
        Eventually.mono h fun _ e => (congrArg (r • ·) e).trans (smul_zero _) }
  let c : ℚ →ₗ[ℚ] (ι → ℚ) := ⟨⟨fun x _ => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (K.mkQ ∘ₗ c) (by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h : ∀ᶠ _ in l, x = 0 := (Submodule.Quotient.mk_eq_zero K).mp hx
    exact h.exists.choose_spec)
  refine ⟨g ∘ₗ K.mkQ, fun u x h => ?_⟩

  have e : K.mkQ u = K.mkQ (c x) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero K).mpr (h.mono fun _ b => sub_eq_zero.mpr b)
  rw [LinearMap.comp_apply, e]
  exact DFunLike.congr_fun hg x

private theorem diff_lim {ι X : Type} (g : (ι → ℚ) →ₗ[ℚ] ℚ)
    {n : ℕ} (p : ι → TupleCochain ℚ X n) (v : Fin (n+1) → X) :
    TupleCochain.diff n (fun t => g (fun i => p i t)) v = g (fun i => TupleCochain.diff n
        (p i) v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [TupleCochain.diff]
    rw [show TupleCochain.first (v 0) (fun t => g (fun i => p i t)) =
      fun t => g (fun i => TupleCochain.first (v 0) (p i) t) from rfl,
      ih (fun i => TupleCochain.first (v 0) (p i)), ← map_sub]
    rfl

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- On small enough U around x, all short steps of the prism see only vanishing d p. -/
private theorem uniformly_locally_zero (F : I × X → Y) (h : Continuous F)
    {n : ℕ} (p : TupleCochain ℚ Y (n+1)) (hp : ∀ y, p.NullAt y) (x : X) :
    ∃ U ∈ 𝓝 x, ∀ t : I, ∀ᶠ s in 𝓝 t,
      TupleCochain.ZeroOn (TupleCochain.prism (fun y => F (t, y)) (fun y => F (s, y)) n p) U := by

  suffices ∃ U ∈ 𝓝 x, ∀ t ∈ univ, ∀ᶠ s in 𝓝 t,
      TupleCochain.ZeroOn (TupleCochain.prism (fun y => F (t,y)) (fun y => F (s,y)) n p) U by simpa
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact ⟨univ, univ_mem, fun _ ht => ht.elim⟩
  · exact fun _ _ e ⟨U, hU, w⟩ => ⟨U, hU, fun t ht => w t (e ht)⟩
  · rintro _ _ ⟨U, hU, w⟩ ⟨V, hV, v⟩
    refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
    rintro t (ht|ht)
    · exact (w t ht).mono fun _ z => z.mono inter_subset_left
    · exact (v t ht).mono fun _ z => z.mono inter_subset_right
  · intro t _
    obtain ⟨A, hA, q⟩ := hp (F (t, x))
    have hn := (h.tendsto (t, x)) hA
    rw [nhds_prod_eq] at hn
    obtain ⟨B, hB, U, hU, k⟩ := mem_prod_iff.mp hn
    refine ⟨interior B, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hB),
      U, hU, fun r hr => ?_⟩
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp hr) fun s hs =>
      q.prism (fun _ hy => k ⟨interior_subset hr, hy⟩) (fun _ hy => k ⟨hs, hy⟩)

private theorem of_locally_constant {P : I → Prop} (h : ∀ t, ∀ᶠ s in 𝓝 t, P t ↔ P s)
    (h0 : P 0) : P 1 := by
  let S := {t | P t}
  have hS : IsClopen S := and_comm.mp
    ⟨isOpen_iff_mem_nhds.mpr fun t ht => (h t).mono fun _ e => e.mp ht,
      isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht =>
        (h t).mono fun _ e => mt e.mpr ht)⟩
  have hU := (isClopen_iff.mp hS).resolve_left (show S.Nonempty from ⟨0, h0⟩).ne_empty
  exact show 1 ∈ S from hU.symm ▸ mem_univ _

private theorem homotopy_primitive (F : I × X → Y) (h : Continuous F)
    {n : ℕ} (p : TupleCochain ℚ Y (n+1)) (hp : ∀ y, (TupleCochain.diff (n+1) p).NullAt y) :
    let L := fun t => TupleCochain.pull (fun x => F (t, x)) (n+1) p
    ∃ q : TupleCochain ℚ X n, (n = 0 → q = 0) ∧
      ∀ x, (L 1 - L 0 - TupleCochain.diff n q).NullAt x := by
  classical
  intro L
  choose U hU z using uniformly_locally_zero F h (TupleCochain.diff (n+1) p) hp
  have fin (A : Finset X) : ∃ q : TupleCochain ℚ X n, (n = 0 → q = 0) ∧
      ∀ x ∈ A, TupleCochain.ZeroOn (L 1 - L 0 - TupleCochain.diff n q) (U x) := by

    apply of_locally_constant (P := fun t => ∃ q : TupleCochain ℚ X n, (n = 0 → q = 0) ∧
      ∀ x ∈ A, TupleCochain.ZeroOn (L t - L 0 - TupleCochain.diff n q) (U x))
    · intro t
      let f := fun (t : I) (x : X) => F (t, x)
      have hs : ∀ᶠ s in 𝓝 t, ∀ x ∈ A,
          TupleCochain.ZeroOn (TupleCochain.prism (f t) (f s) (n+1) (TupleCochain.diff (n+1) p)) (U x) :=
        A.eventually_all.mpr fun x _ => z x t
      filter_upwards [hs] with s hs
      let d := TupleCochain.prism (f t) (f s) n p
      have e (x) (hx : x ∈ A) : TupleCochain.ZeroOn (L s - L t - TupleCochain.diff n d) (U x) := by
        dsimp [L, d, f]
        rw [TupleCochain.prism_identity, add_sub_cancel_right]
        exact hs x hx
      have e0 : n = 0 → d = 0 := by rintro rfl; rfl
      constructor
      · rintro ⟨q, h0, w⟩
        refine ⟨q + d, fun a => by rw [h0 a, e0 a, zero_add], fun x hx => ?_⟩
        rw [TupleCochain.diff_add, show L s - L 0 - (TupleCochain.diff n q +
              TupleCochain.diff n d) =
          (L t - L 0 - TupleCochain.diff n q) + (L s - L t - TupleCochain.diff n d) by abel]
        exact (w x hx).add (e x hx)

      · rintro ⟨q, h0, w⟩
        refine ⟨q - d, fun a => by rw [h0 a, e0 a, sub_self], fun x hx => ?_⟩
        rw [TupleCochain.diff_sub, show L t - L 0 - (TupleCochain.diff n q -
              TupleCochain.diff n d) =
          (L s - L 0 - TupleCochain.diff n q) - (L s - L t - TupleCochain.diff n d) by abel]
        exact (w x hx).sub (e x hx)
    · refine ⟨0, fun _ => rfl, fun x hx => ?_⟩
      rw [show TupleCochain.diff n (0 : TupleCochain ℚ X n) = 0 from map_zero (TupleCochain.d _),
          sub_self, sub_self]
      exact fun _ _ => rfl
  choose q h0 w using fin
  obtain ⟨g, hg⟩ := exists_linear_limit (atTop : Filter (Finset X))
  refine ⟨fun v => g (fun A => q A v), fun hn => ?_,
    fun x => ⟨U x, hU x, fun v hv => ?_⟩⟩
  · funext v
    exact hg _ 0 (Eventually.of_forall fun A => by rw [h0 A hn]; rfl)
  · rw [Pi.sub_apply, diff_lim]
    refine sub_eq_zero.mpr (Eq.symm <| hg _ _ ?_)
    filter_upwards [eventually_ge_atTop ({x} : Finset X)] with A hA
    exact (sub_eq_zero.mp (w A x (hA (Finset.mem_singleton_self x)) v hv)).symm

theorem pull_homotopy {f g : C(X, Y)} (h : f.Homotopy g) (n : ℕ) :
    (pullback (R := ℚ) _ f.continuous).onH n = (pullback _ g.continuous).onH n := by
  symm
  apply Complex.Map.onH_congr
  rintro ⟨c, hc⟩
  obtain ⟨p, rfl⟩ := germ_surjective univ ℚ n c
  change germ univ _ (TupleCochain.pull g _ p) - germ univ _ (TupleCochain.pull f _ p) ∈
    (absolute ℚ X).B _
  rw [← map_sub]
  obtain ⟨q, hq, e⟩ := homotopy_primitive h h.continuous p
    (fun y => (germ_Z univ).mp hc y (mem_univ _))
  dsimp only at e
  rw [show (fun x => h (0, x)) = f by ext; simp, show (fun x => h (1, x)) = g by ext; simp] at e
  rw [(germ_eq univ).mpr (fun x _ => e x)]
  cases n with
  | zero =>
    rw [hq rfl, show TupleCochain.diff 0 (0 : TupleCochain ℚ X 0) = 0 from map_zero
        (TupleCochain.d _), map_zero]
    exact Submodule.zero_mem _
  | succ n => exact ⟨germ univ _ q,rfl⟩

def homotopyEquiv (h : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (absolute ℚ Y).H n ≃ₗ[ℚ] (absolute ℚ X).H n where
  toFun := (pullback _ h.toFun.continuous).onH n
  invFun := (pullback _ h.invFun.continuous).onH n
  map_add' := map_add _
  map_smul' := map_smul _

  left_inv := fun v => (pullback_comp ..).trans
    ((DFunLike.congr_fun (pull_homotopy h.right_inv.some n) v).trans (pullback_id ..))
  right_inv := fun v => (pullback_comp ..).trans
    ((DFunLike.congr_fun (pull_homotopy h.left_inv.some n) v).trans (pullback_id ..))

theorem invariant_of_homotopyEquiv (h : ContinuousMap.HomotopyEquiv X Y) : χ X = χ Y :=
  (Complex.euler_equiv (homotopyEquiv h)).symm

theorem hasEulerChar_of_homotopyEquiv (h : ContinuousMap.HomotopyEquiv X Y) {n : ℤ}
    (hx : HasEuler X n) :
    HasEuler Y n := ⟨Complex.FiniteCohomology.of_equiv (homotopyEquiv h) hx.1,
        (invariant_of_homotopyEquiv h).symm.trans hx.2⟩

theorem finite_of_homotopy_retract (f : C(X, Y)) (g : C(Y, X))
    (h : (g.comp f).Homotopic (.id _)) (hy : FiniteCohomology Y) : FiniteCohomology X := by
  refine hy.of_injective (fun n => (pullback _ g.continuous).onH n) (fun n =>
    Function.LeftInverse.injective (g := (pullback _ f.continuous).onH n)
    (fun v => (pullback_comp ..).trans
      ((DFunLike.congr_fun (pull_homotopy h.some n) v).trans (pullback_id ..))))

end

end OAI.Topology.AlexanderSpanier.Euler

namespace OAI.Topology.AlexanderSpanier.Euler

noncomputable section

open Set Filter _root_.Topology Function TopologicalSpace
open AlexanderSpanier

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def NeighborhoodExtension (U : Set X) : Prop := ∀ {E : Type} [TopologicalSpace E]
  [NormalSpace E] {A : Set E} (f : E → X),
  IsClosed A → ContinuousOn f A → MapsTo f A U →
    ∃ g : E → X, ∃ V, IsOpen V ∧ A ⊆ V ∧ ContinuousOn g V ∧ EqOn g f A

def LocalExtension (x : X) : Prop := ∃ U ∈ 𝓝 x, NeighborhoodExtension U

theorem localExtension_of_tietze [TietzeExtension.{0} X] (x : X) : LocalExtension x := by
  refine ⟨univ, univ_mem, ?_⟩
  intro E _ _ A f ha hf _
  let k : C(A, X) := ⟨_, hf.domRestrict⟩
  obtain ⟨g, h⟩ := k.exists_restrict_eq ha
  exact ⟨g, univ, isOpen_univ, subset_univ _, g.continuous.continuousOn,
    fun x hx => DFunLike.congr_fun h ⟨x, hx⟩⟩

theorem LocalExtension.retract {x : X} (f : X → Y) (g : Y → X) {u : Set X} {v : Set Y}
    (hu : u ∈ 𝓝 x) (hv : v ∈ 𝓝 (f x))
    (hf : ContinuousOn f u) (hg : ContinuousOn g v)

    (e : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (h : LocalExtension (f x)) : LocalExtension x := by
  obtain ⟨U, hU, H⟩ := h
  refine ⟨{y | y ∈ u ∧ f y ∈ interior v ∧ f y ∈ U ∧ g (f y) = y},
    inter_mem hu (inter_mem ((hf.continuousAt hu) (interior_mem_nhds.mpr hv))
      (inter_mem ((hf.continuousAt hu) hU) e)), ?_⟩
  intro E _ _ A k ha hk m
  obtain ⟨l, V, o, s, ct, z⟩ := H (f ∘ k) ha (hf.comp hk fun _ h => (m h).1)
    (fun _ h => (m h).2.2.1)
  refine ⟨g ∘ l, V ∩ l ⁻¹' interior v,
    ct.isOpen_inter_preimage o isOpen_interior,
    fun x hx => ⟨s hx, show l x ∈ interior v by rw [z hx]; exact (m hx).2.1⟩,
    hg.comp (ct.mono inter_subset_left) (fun _ h => interior_subset h.2),
    fun _ h => (congrArg g (z h)).trans (m h).2.2.2⟩

private theorem extend_over_closed [NormalSpace Y] (f : Y → X) {A D : Set Y} {U : Set X}
    (ha : IsClosed A) (hd : IsClosed D) (m : MapsTo f D (interior U))
    (hf : ContinuousOn f A) (p : NeighborhoodExtension U) (s : D ⊆ A) :
    ∃ (B : Set Y) (g : Y → X), IsClosed B ∧ A ⊆ B ∧ D ⊆ interior B ∧
      EqOn g f A ∧ ContinuousOn g B := by
  classical
  have hc : IsClosed (A ∩ f ⁻¹' (interior U)ᶜ) :=
    hf.preimage_isClosed_of_isClosed ha isOpen_interior.isClosed_compl
  obtain ⟨V, ov, sv, cl⟩ := normal_exists_closure_subset hd hc.isOpen_compl
    (fun _ h t => t.2 (m h))
  obtain ⟨g, G, o, sG, ct, e⟩ := p f (ha.inter (s₂ := closure V) isClosed_closure)
    (hf.mono inter_subset_left) (fun _ h => interior_subset
      (by_contra fun j => (cl h.2) ⟨h.1, j⟩))
  obtain ⟨W, w, a, b⟩ := normal_exists_closure_subset hd (ov.inter o)
    (fun _ h => ⟨sv h, sG ⟨s h, subset_closure (sv h)⟩⟩)
  let r := A.piecewise f g
  have ra : EqOn r f A := fun _ h => ite_eq_left h
  have rc : EqOn r g (closure W) := by
    intro y hy
    by_cases t : y ∈ A
    · exact (ra t).trans (e ⟨t, subset_closure (b hy).1⟩).symm
    exact ite_eq_right t
  exact ⟨A ∪ closure W, r, ha.union isClosed_closure, subset_union_left,
    a.trans (interior_maximal (subset_closure.trans subset_union_right) w), ra,
    (hf.congr ra).union_of_isClosed
      ((ct.mono (b.trans inter_subset_right)).congr rc) ha isClosed_closure⟩

theorem compact_extend [NormalSpace Y] [T2Space Y] {A : Set Y}
    (ha : IsCompact A) (f : Y → X) (hf : ContinuousOn f A)
    (p : ∀ y ∈ A, LocalExtension (f y)) :
    ∃ g : Y → X, ∃ U, IsOpen U ∧ A ⊆ U ∧ ContinuousOn g U ∧ EqOn g f A := by
  let grow (K : Set Y) := ∀ (B : Set Y) (k : Y → X), IsClosed B → A ⊆ B →
    ContinuousOn k B → EqOn k f A →
    ∃ (C : Set Y) (g : Y → X), IsClosed C ∧ B ⊆ C ∧ K ⊆ interior C ∧
      EqOn g f A ∧ ContinuousOn g C
  have r : grow A := by
    refine ha.induction_on ?_ ?_ ?_ ?_
    · exact fun _ _ hb _ hk e => ⟨_, _, hb, .rfl, empty_subset _, e, hk⟩
    · intro S T s h B k b t c e
      obtain ⟨_, _, m, n, q, r, v⟩ := h B k b t c e
      exact ⟨_, _, m, n, s.trans q, r, v⟩
    · intro S T h j B k b t c e
      obtain ⟨_, _, m, n, q, r, v⟩ := h B k b t c e
      obtain ⟨_, _, m', n', q', r', v'⟩ := j _ _ m (t.trans n) v r
      exact ⟨_, _, m', n.trans n', union_subset (q.trans (interior_mono n')) q', r', v'⟩
    · intro y hy
      obtain ⟨U, hU, h⟩ := p y hy
      have m := (hf y hy) (interior_mem_nhds.mpr hU)
      obtain ⟨W, w, s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp m
      obtain ⟨V, v, cl, t⟩ := exists_mem_nhds_isClosed_subset w
      refine ⟨V ∩ A, inter_mem (mem_nhdsWithin_of_mem_nhds v) self_mem_nhdsWithin, ?_⟩
      intro B k b l c e

      have mp : MapsTo k (V ∩ A) (interior U) :=
        fun _ x => (e x.2).symm ▸ show f _ ∈ interior U from s ⟨t x.1, x.2⟩
      obtain ⟨_, _, m, n, q, r, o⟩ := extend_over_closed k b (cl.inter ha.isClosed)
        mp c h (inter_subset_right.trans l)
      exact ⟨_, _, m, n, q, (r.mono l).trans e, o⟩
  obtain ⟨_, _, _, _, s, e, v⟩ := r A f ha.isClosed .rfl hf (fun _ _ => rfl)
  exact ⟨_, _, isOpen_interior, s, v.mono interior_subset, e⟩

theorem contractible [ContractibleSpace X] : HasEuler X 1 :=
  hasEulerChar_of_homotopyEquiv (ContractibleSpace.hequiv_unit X).some.symm hasEuler_contractible

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convex_union {ι : Type} (I : Finset ι) (U : ι → Set E)
    (h : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i)) :
    FiniteCohomology (⋃ i ∈ I, U i) := by
  classical
  induction I using Finset.induction generalizing U with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), U i) = ∅ by simp]
    exact (@hasEuler_empty (∅ : Set E) _ _).1
  | insert j I _ ih =>
    rw [Finset.set_biUnion_insert]
    have r : FiniteCohomology (U j) := by
      rcases (U j).eq_empty_or_nonempty with e|e
      · rw [e]; exact (@hasEuler_empty (∅ : Set E) _ _).1
      have := (hc j).contractibleSpace e
      exact contractible.1
    have s : FiniteCohomology (U j ∩ (⋃ i ∈ I, U i) : Set E) := by
      rw [show U j ∩ (⋃ i ∈ I, U i) = ⋃ i ∈ I, (U j ∩ U i) by simp_rw [inter_iUnion]]
      exact ih _ (fun i => (h j).inter (h i)) (fun i => (hc j).inter (hc i))
    exact ((cover_open (h j) (isOpen_biUnion fun i _ => h i)).union
      ⟨r, rfl⟩ ⟨ih U h hc, rfl⟩ ⟨s, rfl⟩).1

theorem exists_finite_neighborhood {S U : Set E} (hs : IsCompact S) (hu : IsOpen U)
    (h : S ⊆ U) : ∃ V : Set E, S ⊆ V ∧ V ⊆ U ∧ FiniteCohomology V := by
  choose r p q using fun x : S => Metric.mem_nhds_iff.mp (hu.mem_nhds (h x.prop))
  obtain ⟨I, t⟩ := hs.elim_finite_subcover (fun x => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (p _)⟩)
  exact ⟨_, t, iUnion₂_subset fun i _ => q i,
    convex_union _ _ (fun _ => Metric.isOpen_ball) (fun _ => convex_ball ..)⟩

private theorem compact_finite_domination {K : Set X} [Nonempty K]
    (p : ∀ x ∈ K, LocalExtension x) (hk : IsCompact K)
    (f : C(X, K)) (hf : (⟨_, continuous_subtype_val⟩ : C(K, X)).comp f |>.Homotopic (.id _))
    (e : K → E) (he : IsEmbedding e) : FiniteCohomology X := by
  have := isCompact_iff_compactSpace.mp hk
  have cp := isCompact_range he.continuous
  have r := leftInverse_invFun he.injective
  have ct : ContinuousOn (invFun e) (range e) :=
    he.isInducing.continuousOn_iff.mpr
      (continuousOn_id.congr (fun y ⟨x, hx⟩ => hx ▸ congrArg e (r x)))
  obtain ⟨g, U, o, s, c, gK⟩ := compact_extend cp (Subtype.val ∘ invFun e)
    (continuous_subtype_val.comp_continuousOn ct) (fun _ _ => p _ (invFun e _).prop)

  obtain ⟨V, t, v, vr⟩ := exists_finite_neighborhood cp o s
  let i : C(K, V) := ⟨_, he.continuous.subtype_mk fun _ => t (mem_range_self _)⟩
  let a : C(V, X) := ⟨_, (c.mono v).domRestrict⟩
  apply finite_of_homotopy_retract (i.comp f) a _ vr
  have eg : a.comp i = (⟨_, continuous_subtype_val⟩ : C(K, X)) :=
    ContinuousMap.ext fun x =>
      (gK (mem_range_self x)).trans (congrArg Subtype.val (r x))
  change ((a.comp i).comp f).Homotopic _
  rw [eg]
  exact hf

end

theorem localExtension_finiteCohomology [MetrizableSpace X] {K : Set X} (hk : IsCompact K)
    (p : ∀ x ∈ K, LocalExtension x)
    (f : C(X, X)) (mem : ∀ x, f x ∈ K) (hf : f.Homotopic (.id _)) : FiniteCohomology X := by
  let := metrizableSpaceMetric X
  rcases isEmpty_or_nonempty X with h | x
  · exact hasEuler_empty.1
  have : Nonempty K := ⟨⟨_, mem x.some⟩⟩
  have := isCompact_iff_compactSpace.mp hk
  exact compact_finite_domination p hk ⟨_, f.continuous.subtype_mk mem⟩ hf _
    (kuratowskiEmbedding.isometry K).isEmbedding

theorem finite_of_deformation [MetrizableSpace X] {s : Set X} (hs : IsClosed s)
    (p : ∀ x : s, LocalExtension x)
    (f : unitInterval × X → X) (cf : Continuous f)
    (hf : ∀ x ∈ s, f (0, x) = x) (m : ∀ t, MapsTo (fun x => f (t, x)) s s)
    {K : Set X} (hk : IsCompact K) (h : ∀ x ∈ s, f (1, x) ∈ K) : FiniteCohomology s := by
  let g : C(unitInterval × s, s) :=
    ⟨_, (cf.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk (fun x => m _ x.2.prop)⟩
  exact localExtension_finiteCohomology (hs.isClosedEmbedding_subtypeVal.isCompact_preimage hk)
    (fun x _ => p x) (g.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩)
    (fun x => h _ x.prop)
    (.symm ⟨⟨g, fun x => Subtype.ext (hf _ x.prop), fun _ => rfl⟩⟩)

end

end OAI.Topology.AlexanderSpanier.Euler
