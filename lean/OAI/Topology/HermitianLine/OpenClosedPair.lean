import Mathlib.Algebra.Exact.Basic
import OAI.Topology.HermitianLine.CompactCohomology

/-!
The long exact sequence for an open subspace and its closed complement.
-/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc

variable {U X A : Type} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace A]

structure OpenClosedPair (j : U → X) (i : A → X) : Prop where
  openEmbedding : IsOpenEmbedding j
  closedEmbedding : IsClosedEmbedding i
  range_eq_compl : range j = (range i)ᶜ

namespace OpenClosedPair

variable {j : U → X} {i : A → X}

theorem proper (P : OpenClosedPair j i) : IsProperMap i :=
  P.closedEmbedding.isProperMap

theorem disj (P : OpenClosedPair j i) (a) : i a ∉ range j := by
  rw [P.range_eq_compl]
  exact fun h => h (mem_range_self a)

theorem on_range (he : IsEmbedding i) {a : X → ℝ}
    (ha : Continuous (a ∘ i)) : ContinuousOn a (range i) := by
  rintro _ ⟨x, rfl⟩
  unfold ContinuousWithinAt
  rw [← he.map_nhds_eq, tendsto_map'_iff]
  exact ha.continuousAt

theorem exp_discr {a : X → ℝ} {x : X} (ha : ContinuousAt a x)
    (e : ∀ᶠ y in 𝓝 x, Circle.exp (a y) = 1) :
    ∀ᶠ y in 𝓝 x, a y = a x := by
  obtain ⟨f, hx, hf⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph (a x)
  rw [hf] at e
  filter_upwards [ha (f.open_source.mem_nhds hx), e] with y hy hey
  exact f.injOn hy hx (hey.trans e.self_of_nhds.symm)

theorem extend_log [NormalSpace X] {s t : Set X} {u : X → Circle} {a : X → ℝ}
    (hs : IsClosed s) (ht : IsOpen t) (st : s ⊆ t)
    (hu : ContinuousOn u t) (ha : ContinuousOn a s)
    (he : EqOn (Circle.exp ∘ a) u s) :
    ∃ b, Continuous b ∧ EqOn b a s ∧
      ∀ x ∈ s, Circle.exp ∘ b =ᶠ[𝓝 x] u := by
  obtain ⟨b, hb, eb⟩ := Line.extend_cont hs ha

  obtain ⟨f, h0, hf⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph 0
  let r := u / (Circle.exp ∘ b)
  have hr : ContinuousOn r t :=
    hu.div' (Circle.exp.continuous.comp hb).continuousOn
  have re {x} (hx : x ∈ s) : r x = f 0 := by
    rw [← hf, Circle.exp_zero]
    exact div_eq_one.mpr (by rw [comp_apply, eb hx]; exact (he hx).symm)
  obtain ⟨w, wo, ws, wc⟩ := normal_exists_closure_subset hs
    (hr.isOpen_inter_preimage ht f.open_target)
    (fun x hx => ⟨st hx, show r x ∈ _ from (re hx).symm ▸ f.map_source h0⟩)
  have ct : ContinuousOn (f.symm ∘ r) (closure w) :=
    f.symm.continuousOn.comp (hr.mono (wc.trans inter_subset_left))
      (fun _ h => (wc h).2)
  obtain ⟨d, hd, ed⟩ := Line.extend_cont isClosed_closure ct
  refine ⟨d+b, hd.add hb, ?_, ?_⟩
  · intro x hx
    rw [Pi.add_apply, ed (subset_closure (ws hx)), comp_apply, re hx, f.left_inv h0, zero_add]
    exact eb hx
  · intro x hx
    filter_upwards [wo.mem_nhds (ws hx)] with y hy
    rw [comp_apply, Pi.add_apply, Circle.exp_add, ed (subset_closure hy), comp_apply]
    rw [show Circle.exp (f.symm (r y)) = r y by
      rw [hf, f.right_inv (wc (subset_closure hy)).2]]
    exact div_mul_cancel _ _

theorem exists_compact_neighborhood [LocallyCompactSpace X] {V : Type} {v : V} {a : A → V}
    (ht : a =ᶠ[cocompact A] fun _ => v) (hi : IsEmbedding i)
    {K : Set X} (hK : IsCompact K) :
    ∃ (b : X → V) (s : Set X), b ∘ i = a ∧ EqOn b (fun _ => v) s ∧ IsClosed s ∧
      s ∈ cocompact X ∧ s ⊆ Kᶜ := by
  obtain ⟨k, hk, h⟩ := mem_cocompact.mp ht
  obtain ⟨t, tc, ts⟩ := exists_compact_superset (hK.union (hk.image hi.continuous))
  refine ⟨extend i a (fun _ => v), (interior t)ᶜ,
    funext (hi.injective.extend_apply _ _), ?_, isOpen_interior.isClosed_compl,
    mem_of_superset tc.compl_mem_cocompact (compl_subset_compl.mpr interior_subset),
    compl_subset_compl.mpr (subset_union_left.trans ts)⟩
  intro x hx
  by_cases xr : x ∈ range i
  · obtain ⟨y, rfl⟩ := xr
    rw [hi.injective.extend_apply]
    exact h (fun hy => hx (ts (.inr ⟨y, hy, rfl⟩)))
  · exact extend_apply' _ _ _ xr

variable [T2Space X] [T2Space A] [T2Space U] {n : ℕ}

omit [T2Space A] in
theorem push_iff (P : OpenClosedPair j i) (u : Cochain X n) :
    u ∈ range (cochainPush P.openEmbedding n) ↔ ∀ a, i a ∉ u.support := by
  rw [cochainPush_range, P.range_eq_compl]
  constructor
  · exact fun h a ha => h ha (mem_range_self _)
  · rintro h _ hx ⟨a, rfl⟩; exact h a hx

omit [T2Space A] in
theorem relative_boundary_zero (P : OpenClosedPair j i) (u : Cochain X 1)
    (hu : d 1 u ∈ range (cochainPush P.openEmbedding 2))
    (he : cochainPull P.proper 1 u = 0) :
    u ∈ range (cochainPush P.openEmbedding 1) := by
  refine (P.push_iff _).mpr fun a => Cochain.outside_iff.mpr ?_
  have h := Cochain.outside_iff.mp ((P.push_iff _).mp hu a)
  have e : u.real (i a) = 0 :=
    congrFun (congrArg Cochain.real he) a
  exact (exp_discr u.continuous.continuousAt h).mono (fun _ hx => hx.trans e)

variable [LocallyCompactSpace X] [SecondCountableTopology X]

theorem relative_boundary_one (P : OpenClosedPair j i) (u : Cochain X 2) (c : Cochain A 1)
    (hu : d 2 u ∈ range (cochainPush P.openEmbedding 3))
    (he : d 1 c = cochainPull P.proper 2 u) :
    ∃ w, cochainPull P.proper 1 w = c ∧ d 1 w - u ∈ range (cochainPush P.openEmbedding 2) := by
  obtain ⟨b, s, eb, bz, sc, st, sk⟩ :=
    exists_compact_neighborhood c.real_compactlySupported P.closedEmbedding.isEmbedding u.support_compact
  have uz : EqOn u.unit 1 s := fun _ hx => Cochain.outside (sk hx)
  have ir := P.closedEmbedding.isClosed_range
  have hb : ContinuousOn b (range i ∪ s) :=
    (on_range P.closedEmbedding.isEmbedding (by rw [eb]; exact c.continuous)).union_of_isClosed
      (continuousOn_const.congr bz) ir sc
  have bu : EqOn (Circle.exp ∘ b) u.unit (range i ∪ s) := by
    rintro x (⟨a,rfl⟩ | hx)
    · change Circle.exp ((b ∘ i) a) = _
      rw [eb]
      exact congrFun ((d_real_eq _ _).mp he) a
    · rw [comp_apply, bz hx, uz hx]
      exact Circle.exp_zero
  let t := (d 2 u).supportᶜ
  have sub : range i ∪ s ⊆ t := by
    rintro x (⟨a,rfl⟩ | hx)
    · exact (P.push_iff _).mp hu a
    · exact fun h => sk hx (support_d _ h)

  have cu : ContinuousOn u.unit t :=
    Line.on_one.mp (Line.on_iff_eqOn.mpr
      (Line.eqOn_of_val (fun _ hx => Cochain.outside (u := d 2 u) hx)))
  obtain ⟨g, hg, eg, gu⟩ := extend_log (ir.union sc)
    (d 2 u).support_closed.isOpen_compl sub cu hb bu
  have tail : g =ᶠ[cocompact X] 0 :=
    mem_of_superset st (fun _ h => (eg (.inr h)).trans (bz h))
  refine ⟨realCochain g hg tail, Cochain.real_inj (funext (fun a =>
    (eg (.inl (mem_range_self a))).trans (congrFun eb a))),
    (P.push_iff _).mpr fun a => Cochain.outside_iff.mpr ?_⟩
  exact (gu _ (.inl (mem_range_self a))).mono fun _ h => div_eq_one.mpr h

theorem relative_boundary_two (P : OpenClosedPair j i) (u : Cochain X 3) (c : Cochain A 2)
    (he : d 2 c = cochainPull P.proper 3 u) :
    ∃ w, cochainPull P.proper 2 w = c ∧ d 2 w - u ∈ range (cochainPush P.openEmbedding 3) := by
  obtain ⟨b, s, eb, bz, sc, st, sk⟩ :=
    exists_compact_neighborhood c.unit_compactlySupported P.closedEmbedding.isEmbedding u.support_compact
  have uz : u.line.SectionOn b s := by
    have h : u.line.EqOn 1 s := Line.eqOn_of_val (fun _ hx => Cochain.outside (sk hx))
    exact (Line.on_one.mpr (continuousOn_const.congr bz)).matched h.symm
  have bu : u.line.SectionOn b (range i) := by
    rw [← Line.pull_has_iff P.closedEmbedding.isEmbedding, eb]
    exact (d_unit_eq _ _).mp he
  have ir := P.closedEmbedding.isClosed_range
  obtain ⟨t, g, to', ts, hg, eg⟩ := u.locallyTrivial.extend_nhds (ir.union sc) (bu.union uz ir sc)
  have tail : g =ᶠ[cocompact X] 1 :=
    mem_of_superset st (fun _ h => (eg (.inr h)).trans (bz h))
  refine ⟨unitCochain g tail, Cochain.unit_inj (funext (fun a =>
    (eg (.inl (mem_range_self a))).trans (congrFun eb a))),
    (P.push_iff _).mpr fun a => Cochain.outside_iff.mpr ?_⟩
  filter_upwards [to'.mem_nhds (ts (.inl (mem_range_self a)))] with x hx
  exact div_eq_one.mpr (Line.val_of_eqOn (Line.on_iff_eqOn.mp hg) (to'.mem_nhds hx))

/-- Relative extension over a closed set. -/
theorem relative_boundary (P : OpenClosedPair j i) (hn : n ≤ 2)
    (u : Cochain X (n+1)) (c : Cochain A n)
    (hu : d _ u ∈ range (cochainPush P.openEmbedding _))
    (he : d _ c = cochainPull P.proper _ u) :
    ∃ w, cochainPull P.proper _ w = c ∧ d _ w - u ∈ range (cochainPush P.openEmbedding _) := by
  match n with
  | 1 => exact P.relative_boundary_one u c hu he
  | 2 => exact P.relative_boundary_two u c he
  | 0 =>
    refine ⟨0, raw_inj (funext fun _ => rfl), ?_⟩
    rw [map_zero, zero_sub]
    exact (cochainPush P.openEmbedding 1).range.neg_mem
      (P.relative_boundary_zero u hu (he.symm.trans (d_zero c)))
  | _+3 => omega

theorem lift (P : OpenClosedPair j i) (hn : n ≤ 2)
    (c : Cochain A n) (hc : d n c = 0) :
    ∃ w, cochainPull P.proper _ w = c ∧ d _ w ∈ range (cochainPush P.openEmbedding _) := by
  simpa only [sub_zero] using
    P.relative_boundary hn 0 c ⟨0, (map_zero _).trans (map_zero _).symm⟩ (hc.trans (map_zero _).symm)

end OpenClosedPair
end Hc

end

end OAI.Topology.HermitianLine

/-! The long exact sequence for compact supports (through degree 2). -/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc.OpenClosedPair

variable {U X A : Type}
  [TopologicalSpace U] [T2Space U]
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace A] [T2Space A]
  {j : U → X} {i : A → X} {n : ℕ}

omit [T2Space A] in
theorem pushed_cycle (P : OpenClosedPair j i) {u : Cochain U n}
    (h : d _ (cochainPush P.openEmbedding n u) = 0) : d _ u = 0 :=
  cochainPush_inj P.openEmbedding (by rw [cochainPush_d, h, map_zero])

theorem pulled_cycle (P : OpenClosedPair j i) {w : Cochain X n}
    {u : Cochain U (n+1)} (h : d n w = cochainPush P.openEmbedding _ u) :
    d _ (cochainPull P.proper _ w) = 0 := by
  rw [← cochainPull_d, h]
  exact cochainPull_push_zero _ _ P.disj u

def Connects (P : OpenClosedPair j i) (x : Hc A n) (y : Hc U (n+1)) : Prop :=
  ∃ (w : Cochain X (n+1)) (u : Cochain U (n+2)) (hw : d _ (cochainPull P.proper _ w) = 0)
    (hu : d _ u = 0), d _ w = cochainPush P.openEmbedding _ u ∧
      cl (cochainPull P.proper _ w) hw = x ∧ cl u hu = y

theorem Connects.sub {P : OpenClosedPair j i} {x x' : Hc A n} {y y'}
    (h : P.Connects x y) (k : P.Connects x' y') : P.Connects (x-x') (y-y') := by
  obtain ⟨w, u, hw, hu, e, rfl, rfl⟩ := h
  obtain ⟨w', u', hw', hu', e', rfl, rfl⟩ := k
  rw [← cl_sub, ← cl_sub]
  have e'' : d _ (w-w') = cochainPush P.openEmbedding _ (u-u') := by
    rw [map_sub, map_sub, e, e']
  exact ⟨w-w', u-u', P.pulled_cycle e'', _, e'', cl_congr (map_sub _ w w'), rfl⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X]

theorem Connects.zero {P : OpenClosedPair j i} (hn : n < 2) {y : Hc U (n+1)} (h : P.Connects 0 y) :
    y = 0 := by
  obtain ⟨w, u, hw, hu, e, g, rfl⟩ := h
  obtain ⟨c, hc⟩ := cl_eq_zero.mp g
  obtain ⟨t, -, v, hv⟩ := P.relative_boundary hn.le w c ⟨u, e.symm⟩ hc
  refine cl_eq_zero.mpr ⟨-v, cochainPush_inj P.openEmbedding ?_⟩
  rw [map_neg, map_neg, cochainPush_d, hv, map_sub, d_d, e, zero_sub, neg_neg]

theorem Connects.uniq {P : OpenClosedPair j i} (hn : n < 2) {x : Hc A n} {y y'}
    (h : P.Connects x y) (k : P.Connects x y') : y = y' :=
  sub_eq_zero.mp (Connects.zero (P := P) hn ((sub_self x).symm ▸ h.sub k))

theorem connects_total (P : OpenClosedPair j i) (hn : n < 2) (x : Hc A n) :
    ∃ y, P.Connects x y := by
  obtain ⟨c, hc, rfl⟩ := cl_surj x
  obtain ⟨w, g, u, e⟩ := P.lift hn c hc
  have hu := P.pushed_cycle (u := u) (by rw [e, d_d])
  exact ⟨_, w, u, P.pulled_cycle e.symm, hu, e.symm, cl_congr g, rfl⟩

/-- Connecting map. -/
def delta (P : OpenClosedPair j i) (hn : n < 2) : Hc A n →+ Hc U (n+1) :=
  AddMonoidHom.ofMapSub (fun x => (P.connects_total hn x).choose)
    (fun x y => Connects.uniq hn (P.connects_total hn _).choose_spec
      ((P.connects_total hn x).choose_spec.sub (P.connects_total hn y).choose_spec))

theorem delta_connects (P : OpenClosedPair j i) (hn : n < 2) (x : Hc A n) :
    P.Connects x (P.delta hn x) :=
  (P.connects_total hn x).choose_spec

theorem delta_cl (P : OpenClosedPair j i) (hn : n < 2)
    (w : Cochain X (n+1)) (u : Cochain U (n+2))
    (e : d _ w = cochainPush P.openEmbedding _ u) :
    P.delta hn (cl (cochainPull P.proper _ w) (P.pulled_cycle e)) =
      cl u (P.pushed_cycle (by rw [← e, d_d])) :=
  Connects.uniq hn (P.delta_connects hn _) ⟨w, u, _, _, e, rfl, rfl⟩

theorem exact_pull (P : OpenClosedPair j i) (n : ℕ) :
    Exact (push P.openEmbedding n) (pull P.proper n) := by
  intro x
  constructor
  · intro h
    by_cases hn : n ≤ 2
    swap
    · obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
      exact ⟨0, vanishes_above_two.allEq _ _⟩

    obtain ⟨w, hw, rfl⟩ := cl_surj x
    rw [pull_cl] at h
    obtain ⟨c, hc⟩ := cl_eq_zero.mp h
    obtain ⟨t, -, u, hu⟩ := P.relative_boundary hn w c ⟨0, (map_zero _).trans hw.symm⟩ hc
    have ku : d _ (-u) = 0 := P.pushed_cycle (by
      rw [map_neg, hu, map_neg, map_sub, d_d, hw, sub_self, neg_zero])
    refine ⟨cl (-u) ku, ?_⟩
    rw [push_cl]
    exact cl_eq.mpr ⟨-t, by rw [map_neg, map_neg, hu, neg_sub]; abel⟩
  · rintro ⟨y, rfl⟩
    exact pull_push_zero _ _ P.disj _

theorem exact_delta (P : OpenClosedPair j i) (hn : n < 2) :
    Exact (pull P.proper n) (P.delta hn) := by
  intro x
  constructor
  · intro h
    obtain ⟨w, u, hw, hu, e, g, s⟩ := P.delta_connects hn x
    obtain ⟨a, ha⟩ := cl_eq_zero.mp (s.trans h)
    have k : d _ (w - cochainPush P.openEmbedding _ a) = 0 := by
      rw [map_sub, e, ← cochainPush_d, ha, sub_self]
    refine ⟨cl _ k, ?_⟩
    rw [pull_cl]
    exact (cl_congr (by rw [map_sub, cochainPull_push_zero _ _ P.disj, sub_zero])).trans g
  · rintro ⟨y, rfl⟩
    obtain ⟨w, h, rfl⟩ := cl_surj y
    rw [pull_cl]
    exact (P.delta_cl hn w 0 (by rw [h, map_zero])).trans cl_zero

theorem exact_push (P : OpenClosedPair j i) (hn : n < 2) :
    Exact (P.delta hn) (push P.openEmbedding (n+1)) := by
  intro y
  constructor
  · obtain ⟨u, hu, rfl⟩ := cl_surj y
    rw [push_cl]
    intro h
    obtain ⟨w, e⟩ := cl_eq_zero.mp h
    exact ⟨_, P.delta_cl hn w u e⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨w, u, hw, hu, e, g, s⟩ := P.delta_connects hn x
    rw [← s, push_cl]
    exact cl_eq_zero.mpr ⟨w, e⟩

variable {U' X' A' : Type}
  [TopologicalSpace U'] [T2Space U']
  [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X'] [SecondCountableTopology X']
  [TopologicalSpace A'] [T2Space A']
  {j' : U' → X'} {i' : A' → X'}

theorem delta_map (P : OpenClosedPair j i) (Q : OpenClosedPair j' i') (hn : n < 2)
    (L : CochainMap U U') (M : CochainMap X X') (R : CochainMap A A')
    (hl : ∀ u, M.apply (n+2) (cochainPush P.openEmbedding _ u) = cochainPush Q.openEmbedding _
        (L.apply _ u))
    (hr : ∀ w, R.apply (n+1) (cochainPull P.proper _ w) = cochainPull Q.proper _ (M.apply _ w))
    (x : Hc A n) :
    L.H _ (P.delta hn x) = Q.delta hn (R.H n x) := by
  obtain ⟨w, u, hw, hu, e, g, s⟩ := P.delta_connects hn x

  have e' : d _ (M.apply _ w) = cochainPush Q.openEmbedding _ (L.apply _ u) := by
    rw [← M.comm, e, hl]
  rw [← s, ← g, CochainMap.H_cl, CochainMap.H_cl]
  exact (Q.delta_cl hn _ _ e').symm.trans
    (congrArg _ (cl_congr (hr w).symm))

theorem pull_delta (P : OpenClosedPair j i) (Q : OpenClosedPair j' i') (hn : n < 2)
    {u : U' → U} {m : X' → X} {a : A' → A}
    (hu : IsProperMap u) (hm : IsProperMap m) (ha : IsProperMap a)
    (el : j ∘ u = m ∘ j') (er : i ∘ a = m ∘ i')
    (x : Hc A n) :
    pull hu _ (P.delta hn x) = Q.delta hn (pull ha n x) := by
  refine delta_map P Q hn (pullMap hu) (pullMap hm) (pullMap ha) ?_ ?_ x
  · intro v
    apply cochainBase_change hu Q.openEmbedding P.openEmbedding hm el
    rw [Q.range_eq_compl]
    rintro _ hx ⟨y, rfl⟩
    exact P.disj (a y) ((show i (a y) = _ from congrFun er y) ▸ hx)
  · intro w
    apply Eq.trans (cochainPull_comp ha P.proper w).symm
    apply Eq.trans _ (cochainPull_comp Q.proper hm w)
    exact raw_inj (DFunLike.congr_fun
      (rawPull_congr (h := (P.proper.comp ha).continuous)
        (h' := (hm.comp Q.proper).continuous) er) _)

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
private theorem pushEq {f g : U → X} {hf : IsOpenEmbedding f} {hg : IsOpenEmbedding g}
    (e : f = g) : cochainPush hf n = cochainPush hg n := by cases e; rfl

theorem push_delta (P : OpenClosedPair j i) (Q : OpenClosedPair j' i') (hn : n < 2)
    {u : U → U'} {m : X → X'} {a : A → A'}
    (hu : IsOpenEmbedding u) (hm : IsOpenEmbedding m) (ha : IsOpenEmbedding a)
    (el : j' ∘ u = m ∘ j) (er : i' ∘ a = m ∘ i)
    (x : Hc A n) :
    push hu _ (P.delta hn x) = Q.delta hn (push ha n x) := by
  refine delta_map P Q hn (pushMap hu) (pushMap hm) (pushMap ha) ?_ ?_ x
  · intro v
    apply Eq.trans (cochainPush_comp P.openEmbedding hm v).symm
    apply Eq.trans _ (cochainPush_comp hu Q.openEmbedding v)
    rw [pushEq (hg := Q.openEmbedding.comp hu) el.symm]
  · intro w
    symm
    apply cochainBase_change P.proper ha hm Q.proper er.symm
    rintro y ⟨z, hz⟩
    by_cases h : z ∈ range i
    · obtain ⟨b, rfl⟩ := h
      exact ⟨b, Q.closedEmbedding.injective ((congrFun er b).trans hz)⟩
    · obtain ⟨t,rfl⟩ := show z ∈ range j by rw [P.range_eq_compl]; exact h
      exact (Q.disj y ⟨_, (congrFun el t).trans hz⟩).elim

theorem delta_rep (P : OpenClosedPair j i) (hn : n < 2)
    (w : Cochain X (n+1)) (hs : (d _ w).support ⊆ range j)
    {x : Hc A n} (hx : Represents (raw (cochainPull P.proper _ w)) x) :
    Represents (rawPull P.openEmbedding.continuous _ (raw (d _ w))) (P.delta hn x) := by
  obtain ⟨u, e⟩ := (cochainPush_range P.openEmbedding _).mpr hs
  have g := hx.uniq (cl_rep _ (P.pulled_cycle e.symm))
  rw [g, P.delta_cl hn w u e.symm, ← congrArg raw e, (cochainPush_ext _ _).1]
  exact cl_rep _ _

theorem delta_phase (P : OpenClosedPair j i)
    {u : X → Circle} (hu : u =ᶠ[cocompact X] 1)
    (hc : ∀ a, ∀ᶠ t in 𝓝 (i a), ContinuousAt u t)
    {x : Hc A 1} (hx : IsPhase (u ∘ i) x) :
    IsLineClass (Line.of (u ∘ j)) (P.delta (by decide : 1 < 2) x) := by
  rw [← Line.pull_of P.openEmbedding.continuous u]
  apply P.delta_rep (by decide : 1 < 2) (unitCochain u hu) _ hx
  rw [P.range_eq_compl]
  rintro _ h ⟨a, rfl⟩
  refine Cochain.outside_iff.mpr ((hc a).mono (fun t ht => ?_)) h
  change (Line.of u).val t = 1
  exact Line.at_one.mpr ht

theorem delta_bijective (P : OpenClosedPair j i) (hn : n < 2)
    (h₀ : Subsingleton (Hc X n)) (h₁ : Subsingleton (Hc X (n+1))) :
    Bijective (P.delta hn) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (P.exact_delta hn _).mp hx
    rw [h₀.allEq y 0, map_zero]
  · exact fun y => (P.exact_push hn y).mp (h₁.allEq _ 0)

theorem push_injective (P : OpenClosedPair j i) (hn : n < 2)
    (hp : Surjective (pull P.proper n)) : Injective (push P.openEmbedding (n+1)) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := (P.exact_push hn y).mp hy
  exact (P.exact_delta hn x).mpr (hp x)

theorem push_injective_all (P : OpenClosedPair j i)
    (hp : ∀ m, m < 2 → Surjective (pull P.proper m))
    (n : ℕ) : Injective (push P.openEmbedding n) := by
  cases n with
  | zero => exact push_injective_zero _
  | succ n =>
    by_cases h : n < 2
    · exact P.push_injective h (hp _ h)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
      exact fun _ _ _ => vanishes_above_two.allEq _ _

theorem push_surjective (P : OpenClosedPair j i)
    (h : Subsingleton (Hc A n)) : Surjective (push P.openEmbedding n) :=
  fun x => (P.exact_pull n x).mp (h.allEq _ 0)

theorem sum_bijective (P : OpenClosedPair j i)
    (s : Hc A n →+ Hc X n) (hs : ∀ a, pull P.proper n (s a) = a)
    (hi : Injective (push P.openEmbedding n)) :
    Bijective ((push P.openEmbedding n).coprod s) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨u, a⟩ (h : push P.openEmbedding n u + s a = 0)
    have g := congrArg (pull P.proper n) h
    rw [map_add, (P.exact_pull n).apply_apply_eq_zero, hs, zero_add, map_zero] at g
    subst a
    rw [map_zero, add_zero] at h
    exact Prod.ext (hi (h.trans (map_zero _).symm)) rfl
  · intro x
    let a := pull P.proper n x
    obtain ⟨u, g⟩ := (P.exact_pull n (x - s a)).mp (by rw [map_sub, hs, sub_self])
    exact ⟨(u, a), show push P.openEmbedding n u + s a = x by rw [g, sub_add_cancel]⟩

def split (P : OpenClosedPair j i) (s : ∀ m, Hc A m →+ Hc X m)
    (hs : ∀ m a, pull P.proper m (s m a) = a)
    (n : ℕ) : Hc U n × Hc A n ≃+ Hc X n :=
  AddEquiv.ofBijective _ (P.sum_bijective (s _) (hs _)
    (P.push_injective_all (fun m _ a => ⟨_, hs m a⟩) n))

def retract (P : OpenClosedPair j i) {r : X → A} (hr : IsProperMap r) (e : r ∘ i = id)
    (n : ℕ) : Hc U n × Hc A n ≃+ Hc X n :=
  P.split (pull hr) (fun _ => pull_left_inv P.proper hr e) n

def disjoint_sum (P : OpenClosedPair j i) (hi : IsOpenEmbedding i)
    (n : ℕ) : Hc U n × Hc A n ≃+ Hc X n :=
  P.split (push hi) (fun _ => pull_push hi P.proper) n

end Hc.OpenClosedPair

end

end OAI.Topology.HermitianLine
