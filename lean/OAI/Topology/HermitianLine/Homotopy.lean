import OAI.Topology.HermitianLine.OpenClosedPair

/-!
Integer representatives in degree zero and homotopy invariance for cohomology with compact support.
-/

/-! Degree zero compact cohomology as compactly supported integers. -/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc

variable {X Y Z : Type}
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z]
variable {f : X → Y} {g : Y → Z} {n : ℕ}

open Real

/-- Inclusion of the period lattice. -/
def tau : ℤ →+ ℝ where
  toFun z := z * (2 * π)
  map_zero' := by simp
  map_add' := by intros; rw [Int.cast_add,add_mul]

theorem tau_injective : Injective tau := by
  intro a b e
  exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ (by positivity : (2 : ℝ)*π ≠ 0) e)

theorem exp_tau (z : ℤ) : Circle.exp (tau z) = 1 :=
  Circle.exp_eq_one.mpr ⟨_, rfl⟩

theorem rep_zero_uniq {x : Hc X 0} {a b : X → ℝ}
    (ha : Represents (n := 0) a x) (hb : Represents (n := 0) b x) : a = b := by
  obtain ⟨u, hu, ea, rfl⟩ := ha
  obtain ⟨v, hv, eb, e⟩ := hb
  cases cl_inj_zero e
  exact ea.symm.trans eb

theorem exists_int_rep (x : Hc X 0) :
    ∃ a : X → ℤ, Represents (n := 0) (tau ∘ a) x := by
  obtain ⟨u, hu, rfl⟩ := cl_surj x
  choose a ha using fun t => Circle.exp_eq_one.mp (congrFun ((d_real_eq _ _).mp hu) t)
  exact ⟨a, u, hu, funext ha, rfl⟩

abbrev RepresentsInteger (a : X → ℤ) (x : Hc X 0) := Represents (n := 0) (tau ∘ a) x

namespace RepresentsInteger

variable {a b : X → ℤ} {x y : Hc X 0}

theorem unique (ha : RepresentsInteger a x) (hb : RepresentsInteger b x) : a = b :=
  funext fun t => tau_injective (congrFun (rep_zero_uniq ha hb) t)

theorem add (ha : RepresentsInteger a x) (hb : RepresentsInteger b y) :
    RepresentsInteger (a+b) (x+y) := by
  unfold RepresentsInteger
  rw [show tau ∘ (a+b) = (tau ∘ a)+(tau ∘ b) from funext fun _ => map_add ..]
  exact Represents.add ha hb

theorem continuous (ha : RepresentsInteger a x) : Continuous a := by
  rw [continuous_iff_continuousAt]
  intro t
  have el : Continuous (tau ∘ a) := ha.admissible
  have ev :=
    OpenClosedPair.exp_discr (el.continuousAt (x := t)) (Eventually.of_forall fun _ => exp_tau _)
  exact continuousAt_const.congr (ev.mono (fun _ h => tau_injective h.symm))

theorem tail (ha : RepresentsInteger a x) : a =ᶠ[cocompact X] 0 :=
  ha.compactlySupported.mono fun _ h => tau_injective ((show tau _ = (0 : ℝ) from h).trans
    (map_zero _).symm)

theorem pull {p : Y → X} (ha : RepresentsInteger a x) (hp : IsProperMap p) :
    RepresentsInteger (a ∘ p) (Hc.pull hp 0 x) :=
  ha.pull' hp

theorem push (ha : RepresentsInteger a x) (hf : IsOpenEmbedding f)
    {c : Y → ℤ} (e : c ∘ f = a) (z : ∀ y ∉ range f, c y = 0) :
    RepresentsInteger c (Hc.push hf 0 x) := by
  apply ha.push' hf
  · exact congrArg (tau ∘ ·) e
  · intro y hy
    exact (congrArg tau (z y hy)).trans (map_zero _)

end RepresentsInteger

/-- Degree zero evaluation. -/
def number : Hc X 0 →+ (X → ℤ) :=
  AddMonoidHom.mk' (fun x => (exists_int_rep x).choose)
    (fun x y => RepresentsInteger.unique (exists_int_rep _).choose_spec
      (RepresentsInteger.add (exists_int_rep x).choose_spec (exists_int_rep y).choose_spec))

theorem number_spec (x : Hc X 0) : RepresentsInteger (number x) x :=
  (exists_int_rep x).choose_spec

theorem number_injective : Injective (number (X := X)) := by
  intro x y e
  exact (number_spec x).uniq (e.symm ▸ number_spec y)

theorem exists_integer {a : X → ℤ} (ha : Continuous a) (ht : a =ᶠ[cocompact X] 0) :
    ∃ x : Hc X 0, number x = a := by
  let u := realCochain (tau ∘ a)
    (continuous_of_discreteTopology.comp ha)
    (ht.mono fun _ h => (congrArg tau h).trans (map_zero _))
  have hu : d 1 u = 0 := (d_real_eq _ _).mpr (funext fun _ => exp_tau _)
  exact ⟨cl u hu, (number_spec _).unique (cl_rep u hu)⟩

theorem number_pull (hf : IsProperMap f) (x : Hc Y 0) :
    number (pull hf 0 x) = number x ∘ f :=
  (number_spec _).unique ((number_spec x).pull hf)

theorem number_push (hf : IsOpenEmbedding f) (x : Hc X 0) :
    number (push hf 0 x) = extend f (number x) 0 :=
  (number_spec _).unique ((number_spec x).push hf
    (funext (hf.injective.extend_apply _ _)) (extend_apply' _ _))

theorem number_const [PreconnectedSpace X] (x : Hc X 0) (t u : X) :
    number x t = number x u :=
  (isPreconnected_range (number_spec x).continuous).subsingleton
    (mem_range_self _) (mem_range_self _)

theorem zero_noncompact [PreconnectedSpace X] [NoncompactSpace X] :
    Subsingleton (Hc X 0) := by
  constructor
  intro x y
  obtain ⟨t, hx, hy⟩ := ((number_spec x).tail.and (number_spec y).tail).exists
  exact number_injective (funext fun u => by rw [number_const x u t, number_const y u t, hx, hy])

omit [T2Space X] in
theorem eventually_cocompact [CompactSpace X] {p : X → Prop} :
    ∀ᶠ x in cocompact X, p x := by rw [cocompact_eq_bot]; exact eventually_bot

def atPoint [PreconnectedSpace X] [CompactSpace X] (t : X) :
    Hc X 0 ≃+ ℤ :=
  AddEquiv.ofBijective ((Pi.evalAddMonoidHom _ t).comp number) (by
    constructor
    · intro x y h
      exact number_injective (funext fun u =>
        (number_const x u t).trans (h.trans (number_const y t u)))
    · intro z
      obtain ⟨x, hx⟩ := exists_integer (continuous_const (X := X) (y := z)) eventually_cocompact
      exact ⟨x, congrFun hx t⟩)

theorem atPoint_apply [PreconnectedSpace X] [CompactSpace X] (t : X) (x : Hc X 0) :
    atPoint t x = number x t := rfl

theorem discrete [DiscreteTopology X] (n : ℕ) : Subsingleton (Hc X (n+1)) := by
  suffices ∀ x : Hc X (n+1), x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  match n with
  | 0 =>
    obtain ⟨u, _, h, rfl⟩ := phase_surj x
    exact phase_eq_zero.mpr
      ⟨fun t => (u t : ℂ).arg, continuous_of_discreteTopology,
       h.mono (fun t ht => by simp [ht]),funext fun _ => Circle.exp_arg _⟩
  | 1 =>
    obtain ⟨L, _, _, rfl⟩ := lineClass_surj x
    exact lineClass_eq_zero.mpr
      ⟨1, fun _ => Line.within_iff.mpr continuous_of_discreteTopology.continuousWithinAt,
        EventuallyEq.rfl⟩
  | _+2 => exact vanishes_above_two.allEq _ _

theorem empty [IsEmpty X] (n : ℕ) : Subsingleton (Hc X n) := by
  cases n
  · exact ⟨fun _ _ => number_injective (funext fun t => isEmptyElim t)⟩
  · exact discrete _

theorem OpenClosedPair.delta_number [LocallyCompactSpace X] [SecondCountableTopology X]
    {j : Y → X} {i : Z → X} (P : OpenClosedPair j i) (x : Hc Z 0)
    {a : X → ℝ} (ha : Continuous a) (ht : a =ᶠ[cocompact X] 0)
    (h : ∀ z, a =ᶠ[𝓝 (i z)] fun _ => tau (number x z)) :
    IsPhase (Circle.exp ∘ a ∘ j) (P.delta (by decide : 0 < 2) x) := by
  apply P.delta_rep (by decide : 0 < 2) (realCochain _ ha ht)
  · rw [P.range_eq_compl]
    rintro _ hs ⟨z, rfl⟩
    refine Cochain.outside_iff.mpr ((h z).mono (fun t e => ?_)) hs
    change Circle.exp (a t) = 1
    rw [e]
    exact exp_tau _
  · change Represents (n := 0) (a ∘ i) x
    rw [show a ∘ i = tau ∘ number x from funext fun z => (h z).self_of_nhds]
    exact number_spec x

end Hc

end

end OAI.Topology.HermitianLine

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc

variable {X Y Z : Type}
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z]
variable {f : X → Y} {g : Y → Z} {n : ℕ}

open scoped unitInterval

theorem slice_closed (t : Y) : IsClosedEmbedding (Prod.mk t : X → Y × X) :=
  Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ => rfl)
    continuous_snd (continuous_const.prodMk continuous_id)

theorem proper_slice (t : Y) : IsProperMap (Prod.mk t : X → Y × X) :=
  (slice_closed t).isProperMap

omit [T2Space X] in
theorem log_homotopy {u : I × X → Circle} (hu : Continuous u)
    (h : u =ᶠ[cocompact _] 1)
    {a : X → ℝ} (ha : Continuous a) (ht : a =ᶠ[cocompact X] 0)
    (he : Circle.exp ∘ a = u ∘ Prod.mk 0) :
    ∃ b, Continuous b ∧ b =ᶠ[cocompact _] 0 ∧ Circle.exp ∘ b = u ∧ b ∘ Prod.mk 0 = a := by
  have start : ∀ x, (⟨u, hu⟩ : C(I × X, Circle)) (0, x) =
      Circle.exp ((⟨a, ha⟩ : C(X, ℝ)) x) := congrFun he.symm
  have cov := Circle.isCoveringMap_exp
  let b := cov.liftHomotopy _ _ start
  have bz : b ∘ Prod.mk 0 = a := funext (cov.liftHomotopy_zero _ _ start)
  have eb : Circle.exp ∘ b = u := cov.liftHomotopy_lifts _ _ start
  refine ⟨b, b.continuous, ?_, eb, bz⟩

  obtain ⟨k, hk, sk⟩ := mem_cocompact.mp h
  obtain ⟨m, hm, sm⟩ := mem_cocompact.mp ht
  apply tail_of (isProperMap_snd_of_compactSpace.isCompact_preimage
    ((hk.image continuous_snd).union hm))
  rintro ⟨t, x⟩ hx
  have e : (fun s => b (s, x)) = fun _ => 0 := by
    apply cov.eq_of_comp_eq (b.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const _ 0
    · exact (congrFun bz x).trans (sm (fun h => hx (.inr h)))
    · funext s
      exact (congrFun eb (s, x)).trans
        ((sk (fun h => hx (.inl ⟨(s, x), h, rfl⟩))).trans Circle.exp_zero.symm)
  exact congrFun e t

variable [LocallyCompactSpace X] [SecondCountableTopology X]

theorem section_homotopy {L : Line (I × X)}
    (hL : L.LocallyTrivial) (h : L.CompactlySupported)
    {u : X → Circle} (hu : (L.pull (Prod.mk 0)).IsSection u) (ht : u =ᶠ[cocompact X] 1) :
    ∃ v, L.IsSection v ∧ v =ᶠ[cocompact _] 1 ∧ v ∘ Prod.mk 0 = u := by
  obtain ⟨k, hk, sk⟩ := h.compact
  obtain ⟨m, hm, sm⟩ := mem_cocompact.mp ht
  obtain ⟨s, hs, ss⟩ := exists_compact_superset ((hk.image continuous_snd).union hm)
  let w := (Prod.snd : I × X → X) ⁻¹' (interior s)ᶜ
  have wc : IsClosed w := isOpen_interior.isClosed_compl.preimage continuous_snd

  have wk : w ⊆ kᶜ := fun z hz zk => hz (ss (.inl ⟨z, zk, rfl⟩))
  have wu : EqOn (u ∘ Prod.snd) 1 w :=
    fun _ hz => sm (fun h => hz (ss (.inr h)))
  have ir := slice_closed (X := X) (0 : I)
  have bu : L.SectionOn (u ∘ Prod.snd) (range (Prod.mk 0)) :=
    (Line.pull_has_iff ir.isEmbedding _ _).mp hu
  have wu' : L.SectionOn (u ∘ Prod.snd) w :=
    (Line.on_one.mpr (continuousOn_const.congr wu)).matched (sk.mono wk).symm
  have star (t : I) : MapsTo (fun z : I × X => (t * z.1, z.2))
      (range (Prod.mk 0) ∪ w) (range (Prod.mk 0) ∪ w) := by
    rintro _ (⟨x,rfl⟩ | h)
    · exact .inl ⟨x, by simp⟩
    · exact .inr h
  obtain ⟨v, hv, e⟩ := hL.homotopy (ir.isClosed_range.union wc)
    (fun _ => .inl (mem_range_self _)) star (bu.union wu' ir.isClosed_range wc)
  refine ⟨v, hv, ?_, funext (fun x => e (.inl (mem_range_self x)))⟩
  apply tail_of (isProperMap_snd_of_compactSpace.isCompact_preimage hs)
  intro z hz
  have zw : z ∈ w := fun h => hz (show z.2 ∈ s from interior_subset h)
  exact (e (.inr zw)).trans (wu zw)

theorem pull_bottom_injective :
    Injective (pull (proper_slice (X := X) (0 : I)) n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  match n with
  | 0 =>
    apply number_injective
    rw [map_zero]
    funext z
    have e := congrArg number hx
    rw [number_pull, map_zero] at e
    have c := isPreconnected_range
      ((number_spec x).continuous.comp
        (continuous_id.prodMk (continuous_const (y := z.2))))
    exact (c.subsingleton (mem_range_self z.1) (mem_range_self 0)).trans (congrFun e z.2)
  | 1 =>
    obtain ⟨u, hu, h, rfl⟩ := phase_surj x
    obtain ⟨a, ha, ht, he⟩ := ((phase_spec u hu h).pull (proper_slice 0)).eq_zero.mp hx
    obtain ⟨b, hb, t, e, _⟩ := log_homotopy hu h ha ht he
    exact phase_eq_zero.mpr ⟨b, hb, t, e⟩
  | 2 =>
    obtain ⟨L, hL, h, rfl⟩ := lineClass_surj x
    obtain ⟨u, hu, ht⟩ := ((lineClass_spec L hL h).pull (proper_slice 0)).eq_zero.mp hx
    obtain ⟨v, hv, t, _⟩ := section_homotopy hL h hu ht
    exact lineClass_eq_zero.mpr ⟨v, hv, t⟩
  | _+3 => exact vanishes_above_two.allEq _ _

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem slice_snd [CompactSpace Y] (t : Y) (x : Hc X n) :
    pull (proper_slice t) n (pull isProperMap_snd_of_compactSpace n x) = x :=
  pull_left_inv _ _ rfl x

theorem pull_snd_surjective :
    Surjective (pull (isProperMap_snd_of_compactSpace (X := I) (Y := X)) n) :=
  fun _ => ⟨_, pull_bottom_injective (slice_snd 0 _)⟩

theorem slice_eq (s t : I) :
    pull (proper_slice (X := X) s) n = pull (proper_slice t) n :=
  AddMonoidHom.ext fun y => by
    obtain ⟨x, rfl⟩ := pull_snd_surjective y
    rw [slice_snd, slice_snd]

theorem pull_homotopy {p q : X → Y} {hp : IsProperMap p} {hq : IsProperMap q}
    {H : I × X → Y} (h : IsProperMap H)
    (e : H ∘ Prod.mk 0 = p) (e' : H ∘ Prod.mk 1 = q) :
    pull hp n = pull hq n := by
  rw [← pull_congr (hf := h.comp (proper_slice 0)) e,
      ← pull_congr (hf := h.comp (proper_slice 1)) e']
  exact AddMonoidHom.ext fun _ => by rw [pull_comp (proper_slice 0) h,pull_comp (proper_slice 1) h,slice_eq 0 1]

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem push_homotopy [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {p q : X → Y} {hp : IsOpenEmbedding p} {hq : IsOpenEmbedding q}
    {H : I × X → Y}
    (h : IsOpenEmbedding (fun z => (z.1, H z)))
    (e : H ∘ Prod.mk 0 = p) (e' : H ∘ Prod.mk 1 = q) :
    push hp n = push hq n := by
  refine AddMonoidHom.ext fun x => ?_
  have k (t : I) {r} (hr : IsOpenEmbedding r) (et : H ∘ Prod.mk t = r) :
      push hr n x =
        pull (proper_slice t) n (push h n (pull isProperMap_snd_of_compactSpace n x)) := by
    cases et
    refine (base_change (proper_slice t) hr h (proper_slice t) rfl ?_ _).trans ?_ |>.symm
    · rintro y ⟨⟨s, a⟩, eq⟩
      have : s = t := congrArg Prod.fst eq
      subst s
      exact ⟨a, congrArg Prod.snd eq⟩
    · rw [slice_snd]
  rw [k _ hp e, k _ hq e', slice_eq 0 1]

theorem contractible_snd [CompactSpace Y] [ContractibleSpace Y] [SecondCountableTopology Y] :
    Bijective (pull (isProperMap_snd_of_compactSpace (X := Y) (Y := X)) n) := by
  obtain ⟨p, ⟨h⟩⟩ := id_nullhomotopic Y
  constructor
  · exact (show LeftInverse _ _ from slice_snd p).injective
  · intro x
    use pull (proper_slice p) n x
    have hh := (h.continuous.isProperMap.prodMap (isProperMap_id (X := X))).comp
      (Homeomorph.prodAssoc _ _ _).symm.isProperMap
    rw [← pull_comp, ← pull_homotopy (hp := isProperMap_id) hh, pull_id]
    · funext ⟨y, t⟩; exact Prod.ext (h.apply_zero y) rfl
    · funext ⟨y, t⟩; exact Prod.ext (h.apply_one y) rfl

theorem vanishes_of_proper_escape
    (h : ∀ k : Set X, IsCompact k → ∃ H : I × X → X, IsProperMap H ∧
      H ∘ Prod.mk 0 = id ∧ ∀ x, H (1, x) ∉ k) (n : ℕ) :
    Subsingleton (Hc X n) := by
  suffices ∀ x : Hc X n, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨u, hu, rfl⟩ := cl_surj x
  obtain ⟨H, p, e, out⟩ := h _ u.support_compact
  rw [← pull_id (cl _ _), pull_homotopy (hq := p.comp (proper_slice 1)) p e rfl, pull_cl]
  exact (cl_congr (raw_inj (funext fun x => rawPull_zero _ _ x
    (Cochain.outside (out x))))).trans cl_zero

open scoped NNReal

theorem ray_prod (n : ℕ) : Subsingleton (Hc (ℝ≥0 × X) n) := by
  apply vanishes_of_proper_escape
  intro k hk
  obtain ⟨R, hR⟩ := (hk.image continuous_fst).bddAbove
  let a (t : I) := Real.toNNReal t.val * (R+1)
  have ca : Continuous a := by unfold a; fun_prop
  let H (z : I × (ℝ≥0 × X)) := (z.2.1 + a z.1, z.2.2)
  let F (z) := (z.1, H z)
  let G (z : I × (ℝ≥0 × X)) := (z.1, z.2.1 - a z.1, z.2.2)
  have he : LeftInverse G F := by intro; simp [G,F,H]
  have hf := he.isClosedEmbedding (by unfold G; fun_prop) (by unfold F H; fun_prop)
  refine ⟨H, isProperMap_snd_of_compactSpace.comp hf.isProperMap, ?_, ?_⟩
  · funext; simp [H, a]
  · rintro ⟨r, x⟩ h
    have h' := hR (mem_image_of_mem _ h)
    simp only [H, a, show (1 : I).val = 1 from rfl, Real.toNNReal_one, one_mul] at h'
    exact (not_lt_of_ge h') (lt_of_lt_of_le (lt_add_one R) (le_add_self))

end Hc

end

end OAI.Topology.HermitianLine
