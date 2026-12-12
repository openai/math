module

public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Realization

/-!
# Stable differential action

A differential acts when its direct sum with another differential is realizable.
A partial swap extracts the action on one tensor factor.
-/

@[expose] public noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Microstates StateSpace CAT Equiv

variable {ι κ μ ν α β σ τ : Type}

/-- Swap just left blocks (cf. `Microstates.swapLeft`). -/
def partialSwap (ι μ α : Type) : Perm ((ι ⊕ μ) ⊕ (ι ⊕ α)) :=
  ((sumComm ι μ).sumCongr (.refl _)).trans <|
  (sumSumSumComm ..).trans <|
  ((sumComm μ ι).sumCongr (.refl _))

/-- Square of differentials with vertical reindexing. -/
def Match (p : ι ≃ μ) (q : κ ≃ ν) (e : Chart ι κ) (f : Chart μ ν) : Prop :=
  e.trans (reindexChart q) = (reindexChart p).trans f

lemma partialSwap_match (e : Chart ι κ) (f : Chart μ ν) (g : Chart α β) :
    Match (partialSwap ..) (partialSwap ..)
      (side (side e f) (side e g)) (side (side e f) (side e g)) := by
  refine Equiv.ext fun v => funext ?_
  rintro ((_ | _) | (_ | _)) <;> rfl

lemma swap_match (e : Chart ι κ) (f : Chart μ ν) :
    Match (sumComm ..) (sumComm ..) (side e f) (side f e) := by
  refine Equiv.ext fun v => funext ?_
  rintro (_ | _) <;> rfl

lemma zip_match (e : Chart ι κ) (f : Chart μ ν) (g : Chart α β) (h : Chart σ τ) :
    Match (sumSumSumComm ..) (sumSumSumComm ..)
      (side (side e f) (side g h)) (side (side e g) (side f h)) := by
  refine Equiv.ext fun v => funext ?_
  rintro ((_ | _) | (_ | _)) <;> rfl

lemma assoc_match (e : Chart ι κ) (f : Chart μ ν) (g : Chart α β) :
    Match (sumAssoc ..) (sumAssoc ..)
      (side (side e f) g) (side e (side f g)) := by
  refine Equiv.ext fun v => funext ?_
  rintro (_ | (_ | _)) <;> rfl

lemma flip_match (e : Chart ι κ) (f : Chart μ ν) (g : Chart α β) :
    Match (sumCongr (.refl _) (sumComm ..)) (sumCongr (.refl _) (sumComm ..))
      (side e (side f g)) (side e (side g f)) := by
  refine Equiv.ext fun v => funext ?_
  rintro (_ | (_ | _)) <;> rfl

lemma side_trans (e : Chart ι κ) (f : Chart μ ν) (e' : Chart κ α) (f' : Chart ν β) :
    side (e.trans e') (f.trans f') = (side e f).trans (side e' f') := rfl

variable [Finite ι] [Finite κ] [Finite μ] [Finite ν]
  [Finite α] [Finite β] [Finite σ] [Finite τ]
  {e : Chart ι κ} {f : Chart μ ν} {g : Chart α β} {d : Microstates}

lemma Match.cut {p q} (hm : Match p q e f) (he : Realizable e) : Realizable f := by
  have h := (cut_reindexChart p).symm.trans (he.trans (cut_reindexChart q))
  rwa [hm, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans] at h

lemma cut_swap (h : Realizable (side e f)) : Realizable (side f e) := (swap_match ..).cut h

lemma cut_zip {h : Chart σ τ} (he : Realizable (side e f)) (hg : Realizable (side g h)) :
    Realizable (side (side e g) (side f h)) :=
  (zip_match ..).cut (he.side hg)

lemma cut_trans {e' : Chart κ α} {f' : Chart ν β}
    (h : Realizable (side e f)) (h' : Realizable (side e' f')) :
    Realizable (side (e.trans e') (f.trans f')) := by
  rw [side_trans]
  exact h.trans h'

/-- Admits implementation after balancing. -/
def StablyRealizable (e : Chart ι κ) : Prop :=
  ∃ (μ ν : Type) (_ : Finite μ) (_ : Finite ν) (f : Chart μ ν), Realizable (side e f)

lemma stable_of (h : Realizable (side e f)) : StablyRealizable e :=
  ⟨_, _, inferInstance, inferInstance, _, h⟩

lemma Realizable.evenly (h : Realizable e) : StablyRealizable e := stable_of (h.side h)

lemma stable_side (he : StablyRealizable e) (hf : StablyRealizable f) : StablyRealizable (side e f) := by
  obtain ⟨_, _, _, _, _, he⟩ := he
  obtain ⟨_, _, _, _, _, hf⟩ := hf
  exact stable_of (cut_zip he hf)

lemma align {e' : Chart κ α} (he : StablyRealizable e) (he' : StablyRealizable e') :
    ∃ (μ ν β : Type) (_ : Finite μ) (_ : Finite ν) (_ : Finite β)
      (f : Chart μ ν) (f' : Chart ν β), Realizable (side e f) ∧ Realizable (side e' f') := by
  obtain ⟨_, U, _, _, _, he⟩ := he
  obtain ⟨V, _, _, _, _, he'⟩ := he'
  have h := (assoc_match ..).cut (he.side (cut_refl V))
  have h' := (assoc_match ..).cut (he'.side (cut_refl U))
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance,
    _, _, h, (flip_match ..).cut h'⟩

lemma StablyRealizable.trans {e' : Chart κ α} (he : StablyRealizable e) (he' : StablyRealizable e') :
    StablyRealizable (e.trans e') := by
  obtain ⟨_, _, _, _, _, _, _, _, h, h'⟩ := align he he'
  exact stable_of (cut_trans h h')

/-! ## Partial swap -/

variable [Facts] [Ready]

lemma Match.move {p q} (hm : Match p q e f) (he : Realizable e) (x : d.Pad ι) :
    d.reindex q (act e x) = act f (d.reindex p x) := by
  rw [← act_reindexChart, ← act_trans he (cut_reindexChart _), hm,
    act_trans (cut_reindexChart _) (hm.cut he), act_reindexChart]

omit [Ready] in
lemma partialSwap_tensor (x x' : d.Pad ι) (y : d.Pad μ) (z : d.Pad α) :
    d.reindex (partialSwap ..) (d.tensor (d.tensor x y) (d.tensor x' z)) =
      d.tensor (d.tensor x' y) (d.tensor x z) := by
  apply d.address_injective
  simp only [address_reindex, address_tensor, id_eq]
  have rotate {M : Type 1} [CommSemigroup M] (a b c d : M) :
      a*b*(c*d) = c*b*(a*d) := by ac_rfl
  exact rotate _ _ _ _

omit [Ready] in
lemma tensor_inj {x x' : d.Pad ι} {y y' : d.Pad κ}
    (h : d.tensor x y = d.tensor x' y') : x = x' ∧ y = y' := by
  simpa using congrArg d.splitGrade h

lemma partialSwap_act (h : Realizable (side e f)) (h' : Realizable (side e g))
    (x : d.Pad ι) (y : d.Pad μ) (z : d.Pad α) :
    let w := act (side e f) (d.tensor x y)
    let v := act (side e g) (d.tensor x z)
    d.reindex (partialSwap ..) (d.tensor w v) = d.tensor w v := by
  dsimp only
  rw [← act_side h h', (partialSwap_match ..).move (h.side h'), partialSwap_tensor]

lemma split_act (h : Realizable (side e f)) (x : d.Pad ι) (y : d.Pad μ) :
    let w := act (side e f) (d.tensor x y)
    w = d.tensor (d.splitGrade w).1 (d.splitGrade w).2 :=
  d.split_of_swapLeft _ (partialSwap_act h h x y y)

lemma same_first (h : Realizable (side e f)) (h' : Realizable (side e g))
    (x : d.Pad ι) (y : d.Pad μ) (z : d.Pad α) :
    (d.splitGrade (act (side e f) (d.tensor x y))).1 =
      (d.splitGrade (act (side e g) (d.tensor x z))).1 := by
  have jigged := partialSwap_act h h' x y z
  dsimp only at jigged
  rw [split_act h x y, split_act h' x z, partialSwap_tensor] at jigged
  exact (tensor_inj (tensor_inj jigged).2).1

lemma first_exists (e : Chart ι κ) (x : d.Pad ι) :
    ∃ r, ∀ {μ ν : Type} [Finite μ] [Finite ν] {f : Chart μ ν},
      Realizable (side e f) → ∀ y, (d.splitGrade (act (side e f) (d.tensor x y))).1 = r := by
  by_cases h : StablyRealizable e
  · obtain ⟨μ, _, _, _, _, h⟩ := h
    let z : d.Pad μ := Classical.ofNonempty
    exact ⟨_, fun h' y => same_first h' h x y z⟩
  · exact ⟨Classical.ofNonempty, fun h' => (h (stable_of h')).elim⟩

/-- Stable action (junk unless `StablyRealizable`). -/
def stableAct (e : Chart ι κ) (x : d.Pad ι) : d.Pad κ :=
  (first_exists e x).choose

lemma stableAct_first (h : Realizable (side e f)) (x : d.Pad ι) (y : d.Pad μ) :
    (d.splitGrade (act (side e f) (d.tensor x y))).1 = stableAct e x :=
  (first_exists e x).choose_spec h y

lemma stableAct_act (h : Realizable (side e f)) (x : d.Pad ι) (y : d.Pad μ) :
    act (side e f) (d.tensor x y) = d.tensor (stableAct e x) (stableAct f y) := by
  rw [split_act h x y, stableAct_first h, ← stableAct_first (cut_swap h) y x,
    ← d.tensor_comm x y, ← (swap_match ..).move h]
  congr 1
  rw [split_act h x y, d.tensor_comm, splitGrade_tensor, splitGrade_tensor]

lemma stableAct_cut (he : Realizable e) (x : d.Pad ι) : stableAct e x = act e x := by
  rw [← stableAct_first (he.side he) x x, act_side he he, splitGrade_tensor]

lemma stableAct_reindexChart (p : ι ≃ κ) (x : d.Pad ι) :
    stableAct (reindexChart p) x = d.reindex p x := by rw [stableAct_cut (cut_reindexChart _), act_reindexChart]

lemma stableAct_refl (x : d.Pad ι) : stableAct (.refl _) x = x := by
  rw [stableAct_cut (cut_refl _), act_refl]

lemma stableAct_trans {e' : Chart κ α} (he : StablyRealizable e) (he' : StablyRealizable e') (x : d.Pad ι) :
    stableAct (e.trans e') x = stableAct e' (stableAct e x) := by
  obtain ⟨μ, _, _, _, _, _, _, _, h, h'⟩ := align he he'
  let y : d.Pad μ := Classical.ofNonempty
  rw [← stableAct_first (cut_trans h h') x y, side_trans, act_trans h h', stableAct_act h, stableAct_first h']

lemma isometry_stableAct (he : StablyRealizable e) : Isometry (stableAct (d := d) e) := by
  obtain ⟨μ, _, _, _, _, h⟩ := he
  let y : d.Pad μ := Classical.ofNonempty
  refine Isometry.of_dist_eq fun x x' => ?_
  have hsq := congrArg (· ^ 2) ((isometry_act h).dist_eq (d.tensor x y) (d.tensor x' y))
  rw [stableAct_act h, stableAct_act h, sq_tensor, sq_tensor, dist_self, dist_self] at hsq
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (add_right_cancel hsq)

lemma wMap_stableAct (he : StablyRealizable e) : WMap (stableAct (d := d) e) where
  continuous := (isometry_stableAct he).continuous
  map u v hu := by
    obtain ⟨μ, _, _, _, f, h⟩ := he
    let y : d.Pad μ := Classical.ofNonempty
    let u' : C(Circle, _) := ⟨fun t => d.tensor (u t) y, by fun_prop⟩
    let v' : C(Circle, _) := ⟨fun t => d.tensor (v t) (stableAct f y), by fun_prop⟩
    have heq := (wMap_act h).map u' v' fun t => by
      change act _ (d.tensor (u t) y) = d.tensor _ _
      rw [stableAct_act h, hu]
    rw [← d.wMap_tensor.map u (.const _ y) u' (fun _ => rfl),
      ← d.wMap_tensor.map v (.const _ (stableAct f y)) v' (fun _ => rfl), stableAct_act h] at heq
    exact (tensor_inj heq).1

/-! ## Tensor product and grading -/

omit [Ready] in
lemma zip_tensor (x : d.Pad ι) (y : d.Pad μ) (z : d.Pad α) (w : d.Pad σ) :
    d.reindex (sumSumSumComm ..) (d.tensor (d.tensor x y) (d.tensor z w)) =
      d.tensor (d.tensor x z) (d.tensor y w) := by
  apply d.address_injective
  simp only [address_reindex, address_tensor, id_eq]
  exact mul_mul_mul_comm _ _ _ _

lemma zip_stableAct {h : Chart σ τ} (he : Realizable (side e f)) (hg : Realizable (side g h))
    (z : d.Pad (ι ⊕ α)) (w : d.Pad (μ ⊕ σ)) :
    d.reindex (sumSumSumComm ..) (d.tensor (stableAct (side e g) z) (stableAct (side f h) w)) =
      act (side (side e f) (side g h))
        (d.reindex (sumSumSumComm ..) (d.tensor z w)) := by
  rw [← stableAct_act (cut_zip he hg)]
  exact (zip_match ..).move (cut_zip he hg) _

lemma stableAct_side (he : StablyRealizable e) (hg : StablyRealizable g)
    (x : d.Pad ι) (z : d.Pad α) :
    stableAct (side e g) (d.tensor x z) = d.tensor (stableAct e x) (stableAct g z) := by
  obtain ⟨μ, _, _, _, _, he⟩ := he
  obtain ⟨σ, _, _, _, _, hg⟩ := hg
  let y : d.Pad μ := Classical.ofNonempty
  let w : d.Pad σ := Classical.ofNonempty
  have h := zip_stableAct he hg (d.tensor x z) (d.tensor y w)
  rw [zip_tensor, act_side he hg, stableAct_act he, stableAct_act hg, ← zip_tensor] at h
  exact (tensor_inj ((d.isometry_reindex _).injective h)).1

lemma splitGrade_stableAct (he : StablyRealizable e) (hg : StablyRealizable g) (z : d.Pad (ι ⊕ α)) :
    d.splitGrade (stableAct (side e g) z) = (stableAct e (d.splitGrade z).1, stableAct g (d.splitGrade z).2) := by
  obtain ⟨μ, _, _, _, _, he⟩ := he
  obtain ⟨σ, _, _, _, _, hg⟩ := hg
  let w : d.Pad (μ ⊕ σ) := Classical.ofNonempty
  have hp := congrArg d.splitGrade (zip_stableAct he hg z w)
  rw [splitGrade_zip, splitGrade_act he hg, splitGrade_zip, stableAct_act he, stableAct_act hg] at hp
  exact Prod.ext (tensor_inj (congrArg Prod.fst hp)).1 (tensor_inj (congrArg Prod.snd hp)).1

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
