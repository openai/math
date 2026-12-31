module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program.Performance
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface.Shelf
import OAI.NumberTheory.Langlands.LatticeModifications.Width

/-!
# Covering at ordinary widths

Suppose we have lattice covers at the wage upper bound for cofinally wide
viewports. We transfer to a given viewport, at constant price, via
monotonicity in width array-by-array and then lattice completion.
Thus in particular wage saturation passes from smaller to bigger sets
of offers if those covers are available on the bigger set.

This will let us choose anchors in a third chart in
`force:unary`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open Filter Program

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} [U.CI]
  {f : Fleet R p}
  {j : Program f U l y} {hv : j.Valid} {e : I → f.Single} {w : ℝ}

/-- Through arbitrarily wide viewports, there's a cover at unit price
of length within the wage budget. As in `Fleet.SailWide`. -/
@[expose] public def CoversWide (hv : j.Valid) (e) (w : ℝ) :=
  ∀ g : I → ℝ, ∃ v : Viewport U,
    (∀ᶠ i in U.f, g i ≤ v.width i) ∧
    ∃ z, ((j.cap e).book (hv e) v).book.surface.Covers z j.home (fun _ => 1) ∧ rk z ≤ w

namespace CoversWide

variable (h : CoversWide hv e w)
include h

omit [U.CI] in
private lemma budget {c : ℝ} (hc : 0 < c) (a : j.Sample) (ha : a ∈ j.arrays) :
    rk ((sheet hv e).take (rollTab (fun _ => c) a)) ≤ c * w := by
  obtain ⟨v,wide,z,cov,le⟩ := h (fun i => j.v.width i * c)
  have sh (k) : Shadows U j.tier (fun _ => k) (fun _ => k) := Shadows.const k
  rw [mul_comm, ← div_le_iff₀ hc]
  apply le_trans _ ((rk_mono ((sh 1).take_le ha cov)).trans le)
  apply le_of_tendsto_of_tendsto
    ((Capsule.tendsto_roll (hv e) j.v (sh c).top ha).div_const c)
    (Capsule.tendsto_roll (hv e) v (sh 1).top ha)
  filter_upwards [wide, j.v.wide c, v.wide 1] with i width small big
  apply le_trans ((j.cap e).cost_div_le_rate j.v a hc small width)
  unfold Capsule.rate Capsule.cost Capsule.item
  rw [rk_sup_genTail_eq _ _ big, mul_one]

private lemma cover {c : ℝ} (hc : 0 < c) :
    ∃ z, (sheet hv e).surface.Covers z j.home (fun _ => c) ∧ rk z ≤ c * w := by
  -- Directed limit as in Capsule.exists_roll_gt_of.
  classical
  let t : j.price := fun _ => c
  have top : TierTop U j.tier t := (Shadows.const c).top
  let T a := (sheet hv e).take (rollTab t a)
  have inc : MonotoneOn T j.arrays := by
    intro a ha q hq le
    apply OrderSheet.Files.take_mono (Capsule.files_roll (hv e) _ top ha)
      (Capsule.files_roll (hv e) _ top hq)
    refine .of_forall fun y => ?_
    by_cases mem : y.2 ∈ a y.1
    · simp [rollTab, mem, le y.1 mem]
    · simp [rollTab, mem]
  have dir : DirectedOn (· ≤ ·) (T '' j.arrays) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨q,hq,rfl⟩
    obtain ⟨b,hb,ba,bq⟩ := j.arrays_directed a ha q hq
    exact ⟨_,Set.mem_image_of_mem _ hb,inc ha hb ba,inc hq hb bq⟩
  have low : ∀ x ∈ T '' j.arrays, rk x ≤ c * w := by
    rintro _ ⟨a,ha,rfl⟩
    exact h.budget hc a ha
  obtain ⟨z,hz,approx⟩ := directed_rank_limit _
    (j.arrays_nonempty.image _) dir low isClosed_univ.isComplete (Set.subset_univ _)
  refine ⟨z, Capsule.covers_roll (hv e) j.v top (fun _ x => x)
      (fun _ _ _ hd => .of_forall fun _ => hd.le)
      (fun a ha => hz (Set.mem_image_of_mem T ha)), ?_⟩
  by_contra! lt
  obtain ⟨x,hx,g⟩ := approx _ (sub_pos.mpr lt)
  rw [gap_eq, sup_eq_left.mpr (hz hx), sub_lt_sub_iff_left] at g
  exact (low x hx).not_gt g

/-- Expand wage saturation from a subdomain. -/
public lemma shelf {D : Set j.sky} (sub : D ⊆ j.home)
    (small : (sheet hv e).surface.Shelf D w) :
    (sheet hv e).surface.Shelf j.home w := by
  have op : IsOpen j.home := isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen
  have rich : (sheet hv e).surface.Rich j.home := by
    apply OrderSheet.rich_of_covers
    intro c
    rcases le_or_gt c 0 with hc|hc
    · exact ⟨⊥, Surface.covers_free _ (fun _ _ => hc)⟩
    · obtain ⟨z,cov,-⟩ := h.cover hc
      exact ⟨z,cov⟩
  refine ⟨rich, op, ?_⟩
  intro c hc
  have form := rich.forms (.const op c)
  apply le_antisymm _ ((small.height hc).symm.le.trans
    (rk_mono ((small.forms c).extend form sub)))
  rcases hc.eq_or_lt with he|he
  · subst c
    rw [Surface.env_free _ (fun _ _ => le_rfl), Snapshot.rk_bot, zero_mul]
  obtain ⟨z,cov,le⟩ := h.cover he
  exact (rk_mono (form.le cov)).trans le

end CoversWide

end OAI.NumberTheory.Langlands.LatticeModifications.Third
