module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Grant

/-!
# Point exhaustion.

The point witness pays for the jet through each prefix width.
This spells out a displacement consequence of the box grid argument:
the prefix of through-box earnings exhausts the entire through-jet
at this width. All read directly in the picture, as is the box.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open Filter Topology
open scoped Ac
set_option autoImplicit false

/-- `X` is the first width `w` of `B`: the maximal piece killed by this depth. -/
def Initial {α : Type*} [Lattice α] [Ranked α] [Bot α] [Lowers α]
    (w : ℝ) (B X : α) : Prop :=
  X ≤ B ∧ lower w X = ⊥ ∧
    ∀ Y, Y ≤ B → lower w Y = ⊥ → Y ≤ X

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {s : I → Type}
  {U : UFrame I} {c : Capsule C s} {hc : c.Valid U}
  {v : Viewport U}
  {L : Lease c} {a j : ℝ}
  {K : ∀ i, Sb (gen _ (c.bundle i))}
  [Serre.Available.{0}] [U.CI]

omit [U.CI] in
theorem initial_box (paid : L.Cleared hc a) (hv : v.Macro)
    (hj : j ∈ Set.Ioo 0 a) (earn : L.job.JetCert U j K)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d) :
    Initial w (L.box hc v d j)
      (L.box hc v d j ⊓ (c.sound v).tube v.W K w) := by
  let T := (c.sound v).tube v.W K
  have r : (c.sound v).Rate K (L.r j) := earn.rank
  let B := L.box hc v d j
  have bt : B ≤ T (j*d) := (paid.paid v hv hd hj).has.bound hv hd earn
  have dead : lower w (T w) = ⊥ :=
    (r.lower_tube (v.wide _) hw.le).trans (r.tube_nonpos _ (sub_self _).le)
  refine ⟨inf_le_left, bot_unique ((lower_mono _ inf_le_right).trans dead.le),
    fun Y y dy => le_inf y ?_⟩
  rcases le_total w (j*d) with jd|jd
  · have h := clip_mono_left
      (sup_le (y.trans bt) (r.height (v.wide _) jd)) ⊥ w
    unfold T at *
    simp only [clip,gap,lower_sup,dy,dead,sup_bot_eq,inf_bot_eq,
      Snapshot.rk_bot,sub_zero] at h
    apply gap_nonpos.mp
    rw [gap_eq, r.length (v.wide _), max_eq_left hw.le, sub_nonpos]
    refine h.trans ?_
    rw [r.lower_tube (v.wide _) hw.le, r.length (v.wide _), r.length (v.wide _),
      max_eq_left (hw.le.trans jd), max_eq_left (sub_nonneg.mpr jd)]
    exact le_of_eq (by ring)
  · exact (y.trans bt).trans (r.height (v.wide _) jd)

/-- Quantitative exhaustion, rate depending only on the rent function. -/
theorem bill_box (paid : L.Cleared hc a) (hv : v.Macro)
    (hj : j ∈ Set.Ioo 0 a) (earn : L.job.JetCert U j K)
    {w d x : ℝ} (hw : 0 < w) (hd : 0 < d) (xj : x ∈ Set.Ioo 0 j)
    (dep : w ≤ (j-x)*d) :
    ∃ X, Initial w (L.box hc v d j) X ∧
      X ≤ (c.sound v).tube v.W K w ∧
      gap ((c.sound v).tube v.W K w) X ≤ w * (L.r j - L.r x) := by
  let T := (c.sound v).tube v.W K
  have r : (c.sound v).Rate K (L.r j) := earn.rank
  have xa : x ∈ Set.Ioo 0 a := ⟨xj.1,xj.2.trans hj.2⟩
  obtain ⟨J,ej⟩ := paid.witness xa
  let P := (c.sound v).tube v.W J w
  have p : (c.sound v).Rate J (L.r x) := ej.rank
  let B := L.box hc v d j
  let X := B ⊓ T w
  have px : P ≤ X :=
    le_inf ((p.height (v.wide _) dep).trans
      (paid.deliver hv hd hj.2 xj.1 xj.2.le ej))
      (paid.tube_mono v xa xj.2.le ej earn w)
  refine ⟨X, initial_box paid hv hj earn hw hd, inf_le_right, ?_⟩
  rw [gap_eq, sup_eq_left.mpr inf_le_right, r.length (v.wide _), max_eq_left hw.le,
    mul_sub, sub_le_sub_iff_left]
  simpa only [P,p.length (v.wide _), max_eq_left hw.le] using rk_mono px

theorem exhaust_box (paid : L.Cleared hc a) (hv : v.Macro)
    (hj : j ∈ Set.Ioo 0 a) (earn : L.job.JetCert U j K)
    {w ε : ℝ} (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∃ X, Initial w (L.box hc v d j) X ∧
      X ≤ (c.sound v).tube v.W K w ∧
      gap ((c.sound v).tube v.W K w) X ≤ ε := by
  -- lead by a slightly smaller jet
  obtain ⟨x,xj,hx⟩ : ∃ x ∈ Set.Ioo 0 j, w * L.r j - ε < w * L.r x := by
    have h : Tendsto L.r (𝓝[<] j) (𝓝 (L.r j)) := by
      refine (paid.continuous j ⟨hj.1.le,hj.2⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_of_mem_nhds (Ico_mem_nhds hj.1 hj.2)
    exact (Eventually.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hj.1))
      ((h.const_mul w).eventually (lt_mem_nhds (sub_lt_self _ he)))).exists
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (w / (j-x))] with d hd dep
  rw [div_le_iff₀' (sub_pos.mpr xj.2)] at dep
  obtain ⟨X,i,t,k⟩ := bill_box paid hv hj earn hw hd xj dep
  exact ⟨_,i,t,k.trans (by rw [mul_sub]; exact (sub_lt_comm.mp hx).le)⟩

omit [GenericKit] [Serre.Available] in
/-- A grid box is exactly the least upper bound of the bars specified
by grid delivery. -/
lemma grid_box {A : Type*} [Lattice A] [OrderBot A] [Ranked A] [Lowers A]
    {X : A} {K' : ℝ → A} {j d : ℝ} (g : Anchor.Grid X K' j d) (Y : A) :
    X ≤ Y ↔ ∀ x ∈ Set.Ioc 0 j, lower (x*d) (K' x) ≤ Y := by
  constructor
  · exact fun e _ h => (g.deliver h).trans e
  intro h
  have peel (t : ℝ) (ht : 0 < t) : lower t X ≤ Y := by
    refine g.peel (fun z => lower t z ≤ Y)
      (fun e _ hy => (lower_mono t e).trans hy) ?_ (div_pos ht g.depth) ?_
    · intro _ _ _ _ a b
      rw [lower_sup]
      exact sup_le a b
    · intro u x hx hu _ lt
      rw [← lower_add ht.le (mul_nonneg hu g.depth.le)]
      have e : x*d ≤ t + u*d := by
        rw [← sub_le_iff_le_add, ← sub_mul]
        exact ((lt_div_iff₀ g.depth).mp (by linarith only [lt])).le
      exact (lower_anti e _).trans (h x hx)

  obtain ⟨r,size⟩ := g.full g.last
  have pos := mul_pos g.aperture g.depth
  apply gap_nonpos.mp
  have lim : Tendsto (fun t => t*r) (𝓝[>] 0) (𝓝 0) := by
    have zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_mul] using zero.mul_const r
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT pos] with t ht
  refine (gap_anti_right (peel t ht.1) _).trans ?_
  rw [← sup_bot_eq (a := lower t X), ← clip_eq_gap]
  refine (clip_mono_left g.bound ⊥ t).trans ?_
  have top := size 0 le_rfl
  rw [lower_zero, sub_zero,max_eq_left pos.le] at top
  rw [clip,top,size t ht.1.le,max_eq_left (sub_nonneg.mpr ht.2.le)]
  exact le_of_eq (by ring)

/-- Even as box areas can vary, clearance guarantees the boxes grow
with depth (hence so do their initial pieces). -/
theorem mono_box (paid : L.Cleared hc a) (hv : v.Macro)
    (hj : j ∈ Set.Ioo 0 a) {d d' : ℝ} (hd : 0 < d) (le : d ≤ d') :
    L.box hc v d j ≤ L.box hc v d' j := by
  choose! K earn using fun x (hx : x ∈ Set.Ioc 0 j) =>
    paid.witness (show x ∈ Set.Ioo 0 a from ⟨hx.1, hx.2.trans_lt hj.2⟩)
  refine (grid_box (paid.grid hv hd hj earn) _).mpr ?_
  intro x hx
  have r : (c.sound v).Rate (K x) (L.r x) := (earn x hx).rank
  rw [r.lower_tube (v.wide _) (mul_nonneg hx.1.le hd.le), ← sub_mul]
  exact (r.height (v.wide _) (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hx.2))).trans
    (paid.deliver hv (hd.trans_le le) hj.2 hx.1 hx.2 (earn x hx))

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
