module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Bound
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Contact

/-!
# Endgame for bounded problems

If a set T of nonfrozen labels has weight at least m,
its stratum within the subspace H is an intrinsic permissible center.
At final bound zero, we can strip away such strata until there are none.
In gentle mode we use final bound one; T may be taken of size one and
the move along a codimension one stratum preserves linear terms.
This file gives the local calculus for these steps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}

namespace Move

/-- A move along a codimension one subspace within H
remains immersive on linear coordinates. -/
lemma reflects_linear (s : Move P Q) {H I : Ideal P.A}
    (h : Clean H c) (hc : Clean s.C (c+1)) (le : H ≤ s.C)
    (ne : s.strict H ≠ ⊤)
    (hi : I.map s.φ ≤ fil (s.strict H) Q.m 2) :
    I ≤ fil H P.m 2 := by
  by_cases hs : s.C = ⊤
  · rw [s.strict_passive hs] at ne hi
    exact s.order_le_passive hs h.neat ne hi
  have hs' := s.clean_strict h le
  have nh := proper_of_le le hs
  intro x hx
  have hx' := hi (Ideal.mem_map_of_mem s.φ hx)
  by_contra sharp
  have hlin := (h.section_iff nh).mpr sharp
  have hvan : Clean (van x) 1 := by
    have := (clean_bot.section_iff bot_ne_top).mpr
      (fun hyp => sharp (fil_mono bot_le le_rfl hyp))
    rwa [bot_sup_eq] at this
  have : x ∈ fil s.C P.m 2 := by
    by_contra dn
    have := (s.transverse hc le h hvan hlin ((hc.section_iff hs).mpr dn)).1
    rw [map_van] at this
    exact (hs'.section_iff ne).mp this hx'
  have := s.isLocal hs
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ‹x ∈ fil s.C P.m 2›
  have hsY : y ∉ fil H P.m 2 := fun e => sharp (Ideal.add_mem _ e (pow_le_fil hz))
  have hz' : s.φ z ∈ fil (s.strict H) Q.m 2 := by
    have := Ideal.mem_map_of_mem s.φ hz
    rw [Ideal.map_pow] at this
    exact pow_le_fil (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le _) 2 this)
  rw [map_add, Ideal.add_mem_iff_left _ hz'] at hx'
  have e := ((h.section_iff nh).mpr hsY).eq_of_le hc (sup_le le (van_le.mpr hy)) hs
  apply (s.grade_E hs h.neat le ne).not_le
  rw [E, ← e, Ideal.map_sup, map_van]
  exact sup_le (s.map_le_strict.trans le_fil) (van_le.mpr hx')

end Move

open Classical in
def stop (gentle : Prop) : ℕ := if gentle then 1 else 0

lemma stop_one (h : gentle) : stop gentle = 1 := ite_eq_left h
lemma stop_zero (h : ¬ gentle) : stop gentle = 0 := ite_eq_right h
lemma stop_le : stop gentle ≤ 1 := by unfold stop; split <;> decide

structure Heavy (m : ℕ+) (F : Finset ℕ) (w : ℕ → ℕ) (T : Finset ℕ) : Prop where
  disjoint : Disjoint F T
  weight_ge : (m:ℕ) ≤ weight w T

lemma Heavy.exists_pos (h : Heavy m F w T) : ∃ i ∈ T, 0 < w i :=
  exists_pos_of_weight (m.pos.trans_le h.weight_ge)

lemma Heavy.union_ge (h : Heavy m F w T) : (m:ℕ) ≤ weight w (F ∪ T) :=
  h.weight_ge.trans (weight_mono w Finset.subset_union_right)

namespace Problem

def stratum (p : Problem P m) (B : Border P) (T : Finset ℕ) : Ideal P.A :=
  p.H ⊔ B.zone T

lemma stratum_proper : p.stratum B T ≠ ⊤ ↔ p.H ≠ ⊤ ∧ T ⊆ B.active := by
  rw [← B.zone_proper, ← le_m_iff, ← le_m_iff, ← le_m_iff]
  exact sup_le_iff

variable {r t : ℕ}

namespace Bound

section

variable (h : p.Bound B F c w r) (heavy : Heavy m F w T) (labels : T ⊆ B.labels)
include h heavy labels

lemma stratum_fit : Fits B (F ∪ T) (p.stratum B T) (c+T.card) :=
  h.fit.zone labels heavy.disjoint

lemma stratum_center : B.Center (F ∪ T) (p.stratum B T) :=
  ⟨_,h.stratum_fit heavy labels⟩

lemma stratum_accept : p.Accept (p.stratum B T) := by
  refine ⟨le_sup_left, (h.order_iff (h.stratum_center heavy labels) le_sup_left _).mpr ?_⟩
  rw [Nat.sub_eq_zero_of_le heavy.union_ge, fil_zero]
  exact le_top

lemma stratum_le {q : Problem P m} (sim : Similar B p q) :
    q.stratum B T ≤ p.stratum B T :=
  sup_le ((sim.accept (h.stratum_center heavy labels)).mp (h.stratum_accept heavy labels)).le
    le_sup_right

lemma stratum_eq {q : Problem P m} (sim : Similar B p q) (h' : q.Bound B F c w r) :
    p.stratum B T = q.stratum B T :=
  le_antisymm (h'.stratum_le heavy labels sim.symm) (h.stratum_le heavy labels sim)

lemma stratum_permit : p.Permitted B gentle (p.stratum B T) := by
  have a := h.stratum_accept heavy labels
  obtain ⟨i,hi,pos⟩ := heavy.exists_pos
  refine ⟨a, fun hb ne =>
    (B.mem_active.mp ((stratum_proper.mp ne).2 hi) (hb i)).elim,
    fun ne => ⟨a.hit ne, fun _ => ?_⟩⟩
  exact h.divides.trans ((sup_le_sup le_rfl ((B.mon_le_wall (labels hi) pos).trans
    (B.le_zone ((stratum_proper.mp ne).2 hi)))).trans le_fil)

end

lemma strip (h : p.Bound B F c w (stop gentle))
    (heavy : Heavy m F w T) (card : gentle → T.card = 1)
    (x : Cross B B' s (F ∪ T)) (e : p.stratum B T = s.C) :
    (p.turn s).Bound B' F c (reweight w B.n (F ∪ T) m 0) (stop gentle) := by
  have labels : T ⊆ B.labels := Finset.subset_union_right.trans x.center.labels
  have a := e ▸ h.stratum_accept heavy labels
  by_cases hg : gentle
  · rw [stop_one hg] at h ⊢
    have hc := (h.stratum_fit heavy labels).clean
    rw [card hg, e] at hc
    refine h.turn_of_order x a (by rw [fil_zero]; exact le_top)
      (fun _ => heavy.union_ge) ?_
    exact fun ne hi => s.reflects_linear h.fit.clean hc a.le ne (s.map_le_ctrl.trans hi)
  · rw [stop_zero hg] at h ⊢
    exact h.turn x a (by rw [fil_zero]; exact le_top)

end Bound

/-! ## Termination measure for stripping -/

structure Hot (p : Problem P m) (B : Border P) (F : Finset ℕ)
    (w : ℕ → ℕ) (t : ℕ) (T : Finset ℕ) : Prop where
  heavy : Heavy m F w T
  ge : ∀ i ∈ T, t ≤ w i
  proper : p.stratum B T ≠ ⊤

lemma Bound.simple_terminal (h : p.Bound B F c w (stop gentle))
    (cold : ∀ T, ¬ p.Hot B F w 0 T) : p.Simple := by
  intro ne ord
  have e : weight w (B.active \ F) = weight w B.active := by
    have hw := weight_union w (Finset.disjoint_sdiff (s := F) (t := B.active))
    rw [Finset.union_sdiff_of_subset (h.fit.active ne),
      weight_zero_iff.mpr h.null, zero_add] at hw
    exact hw.symm
  have lt : weight w B.active < m := by
    rw [← e]
    exact not_le.mp fun hw => cold _ ⟨⟨Finset.disjoint_sdiff, hw⟩, fun _ _ => Nat.zero_le _,
      stratum_proper.mpr ⟨ne,Finset.sdiff_subset⟩⟩
  have hit : p.Hit := ⟨le_m ne, ord.trans (fil_anti (Nat.le_succ _))⟩
  apply h.low hit
  refine (h.residual_order B.center_max hit.le _).mpr (ord.trans (fil_anti ?_))
  have : stop gentle ≤ 1 := stop_le
  omega

namespace Hot

lemma active (h : p.Hot B F w t T) : T ⊆ B.active := (stratum_proper.mp h.proper).2

lemma labels (h : p.Hot B F w t T) : T ⊆ B.labels :=
  h.active.trans B.active_subset

lemma bound (h : p.Hot B F w t T) : t ≤ B.labels.sup w :=
  let ⟨i,hi,_⟩ := h.heavy.exists_pos
  (h.ge i hi).trans (Finset.le_sup (h.labels hi))

lemma select (hw : NullWeights w F)
    (hex : ∃ T, p.Hot B F w t T)
    (cold : ∀ T, ¬ p.Hot B F w (t+1) T) :
    ∃ T, p.Hot B F w t T ∧ (m = 1 → T.card = 1) ∧
      weight w (F ∪ T) - m < t := by
  obtain ⟨T,h,hmin⟩ := wellFounded_lt.has_min {T | p.Hot B F w t T} hex
  change p.Hot B F w t T at h
  have min (R) (hr : R ⊂ T) : weight w R < m :=
    not_le.mp fun high => hmin R (show p.Hot B F w t R from
      ⟨⟨h.heavy.disjoint.mono_right hr.1, high⟩,
        fun i hi => h.ge i (hr.1 hi),
        stratum_proper.mpr ⟨(stratum_proper.mp h.proper).1, hr.1.trans h.active⟩⟩) hr
  refine ⟨T,h,fun e => ?_,?_⟩
  · obtain ⟨i,hi,pos⟩ := h.heavy.exists_pos
    suffices {i} = T by rw [← this]; exact Finset.card_singleton _
    by_contra hn
    have := min {i} (lt_of_le_of_ne (Finset.singleton_subset_iff.mpr hi) hn)
    rw [weight, Finset.sum_singleton, e] at this
    exact not_lt_of_ge pos this
  · obtain ⟨i,hi,lo⟩ : ∃ i ∈ T, w i ≤ t := by
      by_contra! dn
      exact cold T { h with ge := dn }
    rw [weight_union w h.heavy.disjoint, weight_zero_iff.mpr hw, zero_add]
    have := min _ (Finset.erase_ssubset hi)
    have := h.heavy.weight_ge
    have e : weight w (T.erase i) + w i = weight w T := T.sum_erase_add w hi
    omega

lemma of_strip (x : Cross B B' s (F ∪ T))
    (e : p.stratum B T = s.C)
    (lo : weight w (F ∪ T) - m < t)
    (h : (p.turn s).Hot B' F (reweight w B.n (F ∪ T) m 0) t R) :
    p.Hot B F w t R ∧ R ≠ T := by
  have fresh : B.n ∉ R := by
    intro hm
    have := h.ge B.n hm
    rw [reweight_new, add_zero] at this
    exact not_le_of_gt lo this
  have old (i) (hi : i ∈ R) : i ≠ B.n := fun eq => fresh (eq ▸ hi)
  constructor
  · have hw := h.heavy.weight_ge
    rw [weight_reweight fresh] at hw
    refine ⟨⟨h.heavy.disjoint,hw⟩, fun i hi => ?_,
      stratum_proper.mpr ⟨s.proper_of_strict ((stratum_proper.mp h.proper).1),
        fun _ hi => x.active_old (old _ hi) (h.active hi)⟩⟩
    have := h.ge i hi
    rwa [reweight_old (old i hi)] at this
  · rintro rfl
    apply h.proper
    unfold stratum at e
    change s.strict p.H ⊔ B'.zone R = ⊤
    rw [x.zone_strict Finset.subset_union_right,
      ← s.strict_sup (le_sup_left.trans e.le) (le_sup_right.trans e.le), e, s.strict_center]

end Hot

end Problem

end OAI.NumberTheory.Transcendence.Resolution
