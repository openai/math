module

public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Kernel
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Interpolation

/-!
# Realization of a differential

A family of permutations realizes a differential when it and its inverse
have the prescribed actions on limiting displacements. The induced action
on microstates is independent of the realizing family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Circuit Microstates StateSpace CAT Filter
open scoped Topology

/-- A differential to implement. -/
abbrev Chart (ι κ : Type) := (ι → ℂ) ≃ (κ → ℂ)

variable {ι κ μ ν : Type}

def side (e : Chart ι κ) (f : Chart μ ν) : Chart (ι ⊕ μ) (κ ⊕ ν) :=
  (Equiv.sumArrowEquivProdArrow ..).trans <|
    (e.prodCongr f).trans (Equiv.sumArrowEquivProdArrow ..).symm

lemma side_apply (e : Chart ι κ) (f : Chart μ ν) (v) :
    side e f v = Sum.elim (e (v ∘ Sum.inl)) (f (v ∘ Sum.inr)) := rfl

def reindexChart (p : ι ≃ κ) : Chart ι κ :=
  p.arrowCongr (.refl _)

lemma reindexChart_apply (p : ι ≃ κ) (v) : reindexChart p v = v ∘ p.symm := rfl

abbrev dyad (ι μ : Type) (n) : Deck (ι ⊕ μ) n ≃ Deck ι n × Deck μ n :=
  (ComplexDigits.binary _ _ _).toEquiv

abbrev GridEquiv (ι κ : Type) := ∀ n, Deck ι n ≃ Deck κ n

def beside (p : GridEquiv ι κ) (q : GridEquiv μ ν) : GridEquiv (ι ⊕ μ) (κ ⊕ ν) :=
  fun n => (dyad ι μ n).trans (((p n).prodCongr (q n)).trans (dyad κ ν n).symm)

def margin (p : ι ≃ κ) : GridEquiv ι κ :=
  fun _ => (ComplexDigits.reindex _ p).toEquiv

variable [Finite ι] [Finite κ]

omit [Finite κ] in
lemma differential_margin (p : ι ≃ κ) : HasDifferential (margin p) (reindexChart p) :=
  Eventually.of_forall fun _ _ h => h.precomp p.symm

variable [Finite μ] [Finite ν] {e : Chart ι κ}

omit [Finite κ] [Finite ν] in
lemma differential_beside {f : Chart μ ν} {p q} (hp : HasDifferential p e) (hq : HasDifferential q f) :
    HasDifferential (beside p q) (side e f) := by
  filter_upwards [
    germ_pull (fun n a => (dyad ι μ n a).1)
      (fun n => .comp .fst (.equivalence _)) hp,
    germ_pull (fun n a => (dyad ι μ n a).2)
      (fun n => .comp .snd (.equivalence _)) hq] with _ h₁ h₂ v hv
  obtain ⟨hv, hw⟩ := delta_sum_iff.mp hv
  exact delta_sum_iff.mpr ⟨h₁ _ hv, h₂ _ hw⟩

/-- Implements a differential and its inverse. -/
structure GridRealization (e : Chart ι κ) (p : GridEquiv ι κ) : Prop where
  warp : HasDifferential p e
  back : HasDifferential (fun n => (p n).symm) e.symm

def Realizable (e : Chart ι κ) : Prop := ∃ p, GridRealization e p

lemma GridRealization.cut {p} (h : GridRealization e p) : Realizable e := ⟨_, h⟩

lemma realizes_margin (p : ι ≃ κ) : GridRealization (reindexChart p) (margin p) :=
  ⟨differential_margin p, differential_margin p.symm⟩

lemma cut_reindexChart (p : ι ≃ κ) : Realizable (reindexChart p) := (realizes_margin p).cut

lemma cut_refl (ι : Type) [Finite ι] : Realizable (Equiv.refl (ι → ℂ)) := cut_reindexChart (.refl ι)

lemma GridRealization.symm {p} (hp : GridRealization e p) : GridRealization e.symm (fun n => (p n).symm) :=
  ⟨hp.back, hp.warp⟩

lemma Realizable.symm (h : Realizable e) : Realizable e.symm := by
  obtain ⟨_, hp⟩ := h
  exact hp.symm.cut

lemma GridRealization.trans {f : Chart κ μ} {p q} (hp : GridRealization e p) (hq : GridRealization f q) :
    GridRealization (e.trans f) (fun n => (p n).trans (q n)) :=
  ⟨hp.warp.trans hq.warp, hq.back.trans hp.back⟩

lemma Realizable.trans {f : Chart κ μ} (h : Realizable e) (g : Realizable f) : Realizable (e.trans f) := by
  obtain ⟨_, hp⟩ := h
  obtain ⟨_, hq⟩ := g
  exact (hp.trans hq).cut

lemma GridRealization.side {f : Chart μ ν} {p q} (hp : GridRealization e p) (hq : GridRealization f q) :
    GridRealization (side e f) (beside p q) :=
  ⟨differential_beside hp.warp hq.warp, differential_beside hp.back hq.back⟩

lemma Realizable.side {f : Chart μ ν} (h : Realizable e) (g : Realizable f) : Realizable (side e f) := by
  obtain ⟨_, hp⟩ := h
  obtain ⟨_, hq⟩ := g
  exact (hp.side hq).cut

/-! ## Action by a cut differential -/

variable [Facts] {d : Microstates}

lemma GridRealization.arrives {p} (h : GridRealization e p) {x : d.Series ι} (hx : d.Fine x) :
    ∃ y : d.Pad κ, Realizes (fun n => run (p n) (x n)) y := by
  let y n := run (p n) (x n)
  let z n := gradeQuotient (mixQuot (p n)) (x n ⊠ d.hot _)
  have small : Tendsto (fun n => dist (z n) (y n)) filt (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (h.warp.upper_test h.back e.left_inv hx)
    exact hx.caps.mono fun n hn => dist_capUpper (p n) hn.lower _
  have near : UL.Near u y (d.step κ) := by
    refine .trans ?_ (step_near d p (h.warp.mono fun _ hv w hw => ⟨_, hv w hw⟩))
    simpa only [UL.Near, y, dist_run] using hx.near
  have fine : d.Fine z := by
    refine ⟨(UL.Near.of_tendsto small).trans near, ?_,
      (h.warp.tight h.back e.left_inv hx).congr_dist small⟩
    filter_upwards [hx.caps] with n hn
    have ht : d.Capped (d.hot (Deck κ n)) := caps_anchor _ d.ok le_rfl
    exact ⟨d.ok, Lower.gradeQuotient (Lower.pack hn.lower ht.lower) _, upper_gradeQuotient_mix _ _ ht.upper⟩
  exact ⟨_, fine.realizes.congr_dist small⟩

lemma GridRealization.agree {p q} (hp : GridRealization e p) (hq : GridRealization e q)
    {x : d.Series ι} (hx : d.Fine x) :
    Tendsto (fun n => dist (run (p n) (x n)) (run (q n) (x n))) filt (𝓝 0) := by
  have h := hp.trans hq.symm
  rw [Equiv.self_trans_symm] at h
  refine (h.warp.cheap h.back hx).congr' ?_
  refine Eventually.of_forall fun n => ?_
  change dist (run (p n ⨟ invG (q n)) (x n)) _ = _
  rw [run_seq, ← dist_run (q n), run_inv']

variable [Ready]

lemma act_exists (e : Chart ι κ) (x : d.Pad ι) :
    ∃ y : d.Pad κ, ∀ p, GridRealization e p → Realizes (fun n => run (p n) (x.rep n)) y := by
  by_cases h : Realizable e
  · obtain ⟨_, hp⟩ := h
    obtain ⟨y, hy⟩ := hp.arrives x.fine
    exact ⟨y, fun _ hq => hy.congr_dist (hp.agree hq x.fine)⟩
  · exact ⟨Classical.ofNonempty, fun _ hq => (h hq.cut).elim⟩

/-- Action by a cut differential (junk if not cut). -/
def act (e : Chart ι κ) (x : d.Pad ι) : d.Pad κ :=
  (act_exists e x).choose

lemma GridRealization.realizes {p} (hp : GridRealization e p) {a : d.Series ι} {x : d.Pad ι}
    (hx : Realizes a x) :
    Realizes (fun n => run (p n) (a n)) (act e x) := by
  apply ((act_exists e x).choose_spec p hp).congr_dist
  simpa only [dist_run] using (x.realizes.eq_iff hx).mp rfl

lemma act_reindexChart (p : ι ≃ κ) (x : d.Pad ι) :
    act (reindexChart p) x = d.reindex p x :=
  ((realizes_margin p).realizes x.realizes).unique (x.realizes.reindex _)

lemma act_refl (x : d.Pad ι) : act (.refl _) x = x :=
  (act_reindexChart (.refl _) x).trans (d.reindex_refl _)

lemma act_trans {f : Chart κ μ} (h : Realizable e) (g : Realizable f) (x : d.Pad ι) :
    act (e.trans f) x = act f (act e x) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  refine ((hp.trans hq).realizes x.realizes).unique ?_
  apply (hq.realizes (hp.realizes x.realizes)).congr
  exact .of_forall fun n => (run_seq (p n) (q n) (x.rep n)).symm

lemma isometry_act (h : Realizable e) : Isometry (act (d := d) e) := by
  obtain ⟨_, hp⟩ := h
  refine Isometry.of_dist_eq fun x y => ?_
  apply tendsto_nhds_unique
    ((hp.realizes x.realizes).dist (hp.realizes y.realizes))
  simpa only [dist_run] using x.realizes.dist y.realizes

lemma wMap_act (h : Realizable e) : WMap (act (d := d) e) := by
  obtain ⟨p, hp⟩ := h
  exact d.wMap_of_realizes (fun n => run (p n))
    (isometry_act hp.cut).continuous (fun _ => PreservesInterpolation.wMap_run _) (fun _ _ => hp.realizes)

variable {f : Chart μ ν}

lemma act_side (h : Realizable e) (g : Realizable f) (x : d.Pad ι) (y : d.Pad μ) :
    act (side e f) (d.tensor x y) = d.tensor (act e x) (act f y) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  refine ((hp.side hq).realizes (x.realizes.tensor y.realizes)).unique ?_
  refine ((hp.realizes x.realizes).tensor (hq.realizes y.realizes)).congr ?_
  refine .of_forall fun n => ?_
  change run (invG (dyad κ ν n)) (run (p n) (x.rep n) ⊠ run (q n) (y.rep n)) =
    run (dyad ι μ n ⨟ ((p n ⨷ q n) ⨟ invG (dyad κ ν n)))
      (run (invG (dyad ι μ n)) (x.rep n ⊠ y.rep n))
  rw [run_seq, run_seq, run_inv', run_par]

lemma splitGrade_act (h : Realizable e) (g : Realizable f) (x : d.Pad (ι ⊕ μ)) :
    d.splitGrade (act (side e f) x) = (act e (d.splitGrade x).1, act f (d.splitGrade x).2) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ((hp.side hq).realizes x.realizes).splitGrade_eq
    (hp.realizes x.realizes.leftGrade) (hq.realizes x.realizes.rightGrade)
    (fun n => gradeQuotient_run _ _ _ (p n) (q n) (fun _ _ => rfl) _)
    (fun n => gradeKernel_run _ _ _ (p n) (q n) (fun _ _ => rfl) _)

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
