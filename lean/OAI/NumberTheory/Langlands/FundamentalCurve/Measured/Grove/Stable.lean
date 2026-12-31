module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove.Wallet
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# A stable expectation

Choose a positive expectation below root prices, Pareto-minimal simultaneously
on all nonnegative supermartingales. This substitutes for optimizing finite
fronts (§`fc:fm:patch` in Paper 2). By minimality it has stability under splitting
and already is absolutely continuous.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove

open Filter Topology

variable {R G : Type} [CommRing R] (S : Grove R G) (rt : G)

/-- A possibly subprobability mean; only values on valid payoffs matter. -/
structure Trial where
  val : (G → ℝ) → ℝ
  add {p q} : S.Valid rt p → S.Valid rt q → val (p + q) = val p + val q
  smul {p} : S.Valid rt p → ∀ c : ℝ, val (c • p) = c * val p
  mono {p q} : S.Valid rt p → S.Valid rt q →
    (∀ ⦃g⦄, S.Reach rt g → p g ≤ q g) → val p ≤ val q
  bound {p} : S.Cost rt p → val p ≤ p rt

variable {S rt}

instance : Preorder (S.Trial rt) where
  le x y := ∀ ⦃p⦄, S.Cost rt p → x.val p ≤ y.val p
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ a b _ h := (a h).trans (b h)

/-- Pareto-minimal probability mean. -/
def Trial.Stable (x : S.Trial rt) : Prop := Minimal (fun t => t.val 1 = 1) x

namespace Trial

variable (x : S.Trial rt) {p q : G → ℝ}

@[simp] lemma zero : x.val 0 = 0 := by simpa using x.smul .zero 0

lemma neg (hp : S.Valid rt p) : x.val (-p) = -x.val p := by simpa using x.smul hp (-1)

lemma sub (hp : S.Valid rt p) (hq : S.Valid rt q) : x.val (p - q) = x.val p - x.val q := by
  rw [sub_eq_add_neg, x.add hp hq.neg, x.neg hq, sub_eq_add_neg]

lemma nonneg (hp : S.Valid rt p) (h : ∀ ⦃g⦄, S.Reach rt g → 0 ≤ p g) : 0 ≤ x.val p :=
  x.zero ▸ (x.mono .zero hp h)

lemma cost_bound (hc : S.Cost rt q)
    (h : ∀ ⦃g⦄, S.Reach rt g → |p g| ≤ q g) :
    |x.val p| ≤ q rt := by
  apply le_trans _ (x.bound hc)
  have hp : S.Valid rt p := ⟨_,hc,h⟩
  rw [abs_le, ← x.neg hc.valid]
  exact ⟨x.mono hc.valid.neg hp (fun _ r => (abs_le.mp (h r)).1),
    x.mono hp hc.valid (fun _ r => (abs_le.mp (h r)).2)⟩

lemma compact {ι : Type} (x : ι → S.Trial rt) (l : Ultrafilter ι) :
    ∃ y : S.Trial rt, ∀ ⦃p⦄, S.Valid rt p → Tendsto (fun i => (x i).val p) l (𝓝 (y.val p)) := by
  have h (p) (hp : S.Valid rt p) : ∃ a, Tendsto (fun i => (x i).val p) l (𝓝 a) := by
    obtain ⟨q,hc,hq⟩ := hp
    obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -q rt) (b := q rt)).ultrafilter_le_nhds
      (l.map (fun i => (x i).val p))
      (le_principal_iff.mpr (show ∀ᶠ i in (l : Filter ι), _ from
        Eventually.of_forall (fun i => abs_le.mp ((x i).cost_bound hc hq))))
    exact ⟨a,ha⟩
  choose! v hv using h
  refine ⟨⟨v, ?_, ?_, ?_, ?_⟩, fun p => hv p⟩
  · intro p q hp hq
    refine tendsto_nhds_unique (hv _ (hp.add hq)) ?_
    simp_rw [add _ hp hq]
    exact (hv _ hp).add (hv _ hq)
  · intro p hp c
    refine tendsto_nhds_unique (hv _ (hp.smul c)) ?_
    simp_rw [smul _ hp]
    exact (hv _ hp).const_mul _
  · intro p q hp hq h
    exact le_of_tendsto_of_tendsto' (hv _ hp) (hv _ hq) fun _ => mono _ hp hq h
  · intro p hp
    exact le_of_tendsto' (hv _ hp.valid) fun _ => bound _ hp

end Trial

lemma exists_stable (S : Grove R G) (rt : G) : ∃ x : S.Trial rt, x.Stable := by
  let d : S.Trial rt := {
    val := fun p => p rt
    add := by intros; rfl
    smul := by intros; rfl
    mono := fun _ _ h => h (.refl _)
    bound := by intros; exact le_rfl }
  let P : Set (S.Trial rt)ᵒᵈ := {x | x.ofDual.val 1 = 1}
  refine (zorn_le_nonempty₀ P ?_ (.toDual d) rfl).elim fun x hx => ⟨x,hx.2⟩
  intro c hs hc y hy
  let : Nonempty c := ⟨⟨_,hy⟩⟩
  have := hc.directedOn.isDirectedOrder
  let u := Ultrafilter.of (atTop : Filter c)
  obtain ⟨z,hz⟩ := Trial.compact (fun e : c => e.val.ofDual) u
  refine ⟨.toDual z, tendsto_nhds_unique (hz .one)
    (tendsto_const_nhds.congr (fun e => (show e.val.ofDual.val 1 = 1 from hs e.property).symm)), ?_⟩
  intro b hb p hp
  refine le_of_tendsto (hz hp.valid) (Ultrafilter.of_le _ ?_)
  exact (eventually_ge_atTop (⟨b,hb⟩ : c)).mono (fun _ he => he hp)

namespace Trial

variable {x : S.Trial rt} {p q : G → ℝ}

lemma Stable.noLoss (h : x.Stable) (hp : S.Cost rt p) {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ y : S.Trial rt, y ≤ x → 1 - y.val 1 ≤ δ → x.val p ≤ y.val p + ε := by
  by_contra! hh
  let I := Set.Ioi (0 : ℝ)
  choose y hx hd hpay using fun i : I => hh i i.2
  obtain ⟨z,hz⟩ := Trial.compact y (Ultrafilter.of atBot)
  have hxz : z ≤ x := fun _ hq => le_of_tendsto' (hz hq.valid) fun i => hx i hq
  have hz1 : z.val 1 = 1 := by
    apply le_antisymm ((hxz Cost.one).trans h.1.le)
    apply sub_nonpos.mp
    apply le_of_forall_pos_le_add
    intro d hd'
    rw [zero_add]
    refine le_of_tendsto (tendsto_const_nhds.sub (hz .one)) (Ultrafilter.of_le _ ?_)
    exact (eventually_le_atBot (⟨d,hd'⟩ : I)).mono fun i hi => (hd i).trans hi
  have hzle := le_of_tendsto' ((hz hp.valid).add_const ε) fun i => (hpay i).le
  have hxle := (h.2 hz1 hxz) hp
  linarith

variable (x)

lemma mask_le_aux (s : Set G) (hp : S.Cost rt p) : x.val (s.indicator p) ≤ x.val p :=
  x.mono (hp.valid.indicator _) hp.valid (fun g r => by
    by_cases hg : g ∈ s <;> simp [hg,hp.nonneg r])

/-- Mask a trial on a subset. -/
def mask (s : Set G) : S.Trial rt where
  val p := x.val (s.indicator p)
  add {p q} hp hq := (congrArg x.val (s.indicator_add p q)).trans
    (x.add (hp.indicator _) (hq.indicator _))
  smul {p} hp c := (congrArg x.val (s.indicator_smul (fun _ => c) p)).trans
    (x.smul (hp.indicator _) c)
  mono hp hq h := x.mono (hp.indicator _) (hq.indicator _) (fun g r => by
    by_cases hg : g ∈ s <;> simp [hg,h r])
  bound hp := (x.mask_le_aux s hp).trans (x.bound hp)

lemma mask_le (s) : x.mask s ≤ x := fun _ hp => x.mask_le_aux _ hp

lemma mask_union (hp : S.Valid rt p) {s t} (h : Disjoint s t) :
    (x.mask (s ∪ t)).val p = (x.mask s).val p + (x.mask t).val p :=
  (congrArg x.val (Set.indicator_union_of_disjoint h p)).trans
    (x.add (hp.indicator _) (hp.indicator _))

lemma mask_univ (p) : (x.mask Set.univ).val p = x.val p := by simp [mask]

lemma mask_compl (hp : S.Valid rt p) (s) :
    (x.mask s).val p + (x.mask sᶜ).val p = x.val p := by
  rw [← x.mask_union hp disjoint_compl_right, Set.union_compl_self, mask_univ]

variable {x}

lemma Stable.ac (h : x.Stable) (hp : S.Valid rt p) {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ s, (x.mask s).val 1 ≤ δ → |(x.mask s).val p| ≤ ε := by
  obtain ⟨q,hq,hpq⟩ := hp
  obtain ⟨δ,hd,hb⟩ := h.noLoss hq he
  refine ⟨δ,hd, fun s hs => ?_⟩
  have hp : S.Valid rt p := ⟨_,hq,hpq⟩
  apply le_trans _ (show (x.mask s).val q ≤ ε from ?_)
  · rw [abs_le, ← (x.mask s).neg hq.valid]
    exact ⟨mono _ hq.valid.neg hp (fun _ r => (abs_le.mp (hpq r)).1),
      mono _ hp hq.valid (fun _ r => (abs_le.mp (hpq r)).2)⟩
  · have hb' := hb _ (x.mask_le sᶜ)
    have h1 := x.mask_compl .one s
    have hq' := x.mask_compl hq.valid s
    specialize hb' (by linarith [h.1])
    linarith

lemma Stable.pay (h : x.Stable) (hp : S.Cost rt p) (w : ∀ g, S.Wallet g) :
    x.val (fun g => (w g).eval p) = x.val p := by
  have hle (r) (hr : S.Cost rt r) : x.val (fun g => (w g).eval r) ≤ x.val r :=
    x.mono (hr.valid.pay w) hr.valid fun g hg => (w g).le (hr.reach hg)
  let y : S.Trial rt := {
    val p := x.val (fun g => (w g).eval p)
    add h1 h2 := by simp only [map_add]; exact x.add (h1.pay w) (h2.pay w)
    smul h1 c := by simp only [map_smul]; exact x.smul (h1.pay w) c
    mono h1 h2 h := x.mono (h1.pay w) (h2.pay w) fun g hg =>
      (w g).mono (fun _ r => h (hg.trans r))
    bound hr := (hle _ hr).trans (x.bound hr) }
  have hy : y.val 1 = 1 := by
    dsimp [y]
    simp_rw [Wallet.one]
    exact h.1
  exact (hle _ hp).antisymm (h.2 hy hle hp)

lemma Stable.pay_mask (h : x.Stable) (hp : S.Cost rt p) (w : ∀ g, S.Wallet g) (s) :
    (x.mask s).val (fun g => (w g).eval p) = (x.mask s).val p := by
  have hle t := (x.mask t).mono (hp.valid.pay w) hp.valid (fun g hg => (w g).le (hp.reach hg))
  linarith [h.pay hp w, hle s, hle sᶜ, x.mask_compl (hp.valid.pay w) s, x.mask_compl hp.valid s]

lemma mono_mask (x : S.Trial rt) (hp : S.Valid rt p) (hq : S.Valid rt q)
    {s} (hm : ∀ g ∈ s, S.Reach rt g → p g ≤ q g) :
    (x.mask s).val p ≤ (x.mask s).val q :=
  x.mono (hp.indicator _) (hq.indicator _) (fun g r => by
    by_cases hg : g ∈ s
    · simpa [hg] using hm g hg r
    · simp [hg])

lemma Stable.compare (h : x.Stable) (hp : S.Cost rt p) (hq : S.Valid rt q)
    {s : Set G} (hw : ∀ g ∈ s, S.Reach rt g → ∃ w : S.Wallet g, w.eval p ≤ q g) :
    (x.mask s).val p ≤ (x.mask s).val q := by
  let : ∀ g, Nonempty (S.Wallet g) := fun _ => ⟨S.here _⟩
  choose! w hw using hw
  rw [← h.pay_mask hp w s]
  exact x.mono_mask (hp.valid.pay w) hq hw

lemma const (x : S.Trial rt) (c) : x.val (fun _ => c) = c * x.val 1 := by
  rw [← x.smul .one]
  exact congrArg _ (funext fun _ => (mul_one c).symm)

lemma Stable.compare_approx (h : x.Stable) (hp : S.Cost rt p) (hq : S.Valid rt q)
    {s : Set G}
    (hw : ∀ g ∈ s, S.Reach rt g → ∀ ε : ℝ, 0 < ε → ∃ w : S.Wallet g, w.eval p ≤ q g + ε) :
    (x.mask s).val p ≤ (x.mask s).val q := by
  apply le_of_forall_pos_le_add
  intro ε he
  apply (h.compare hp (hq.add (.const ε)) (fun g hg r => hw g hg r ε he)).trans
  rw [add _ hq (.const _), const]
  exact add_le_add le_rfl (mul_le_of_le_one_right he.le ((x.mask s).bound .one))

end Trial
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove
