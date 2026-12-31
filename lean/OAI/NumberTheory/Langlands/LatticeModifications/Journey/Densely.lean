module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Coverage

/-!
# Finite-list density with era accuracy
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Journey

open Filter
open scoped _root_.Topology
set_option autoImplicit false

variable {I M : Type} {U : Filter I} {price : I → ℝ}

section
variable {C : I → Type} [∀ i, Lattice (C i)] [∀ i, OrderBot (C i)] [∀ i, Ranked (C i)]

/-- For positive price. Approaching `v` through finite joins: for any ε>0 and any big enough **fixed**
list L, eventually through U the list gets v to accuracy ε, in price units. -/
def Densely (U : Filter I) (price : I → ℝ) (v : ∀ i, C i)
    (stamps : M → ∀ i, C i) : Prop :=
  Tendsto (fun x : Finset M × I =>
    rdist (v x.2) (x.1.sup fun m => stamps m x.2) / price x.2)
    (atTop.curry U) (𝓝 0)

variable {u v : ∀ i, C i} {s : M → ∀ i, C i} (pos : ∀ i, 0 < price i)
include pos

lemma Densely.of_bounds
    (upper : ∀ m, Tendsto (fun i => gap (s m i) (v i) / price i) U (𝓝 0))
    (cover : ∀ ε : ℝ, 0 < ε → ∃ L : Finset M,
      ∀ᶠ i in U, gap (v i) (L.sup fun m => s m i) ≤ ε * price i) :
    Densely U price v s := by
  simp only [Densely, rdist, add_div]
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add (Inspector.tending_to id (fun L => eventually_ge_atTop L) pos cover) ?_
  intro _ h
  rw [mem_map, mem_curry_iff]
  exact .of_forall fun L => Inspector.tended_by L pos upper h

/-- Points in any dense family lie in `v` (meaning ≤, up to negligible rank). -/
lemma Densely.point (d : Densely U price v s) (m : M) :
    Tendsto (fun i => gap (s m i) (v i) / price i) U (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun _ lt => .of_forall fun i =>
    lt.trans_le (div_nonneg (gap_nonneg ..) (pos i).le), ?_⟩
  intro ε ep
  have p := d.eventually (gt_mem_nhds ep)
  obtain ⟨L, hi, good⟩ :=
    ((eventually_ge_atTop {m}).and (eventually_curry_iff.mp p)).exists
  filter_upwards [good] with i hi'
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (pos i).le) hi'
  rw [rdist_comm]
  have le : s m i ≤ L.sup fun m => s m i :=
    Finset.le_sup (f := fun m => s m i) (hi (Finset.mem_singleton_self m))
  exact (gap_mono_left le (v i)).trans (gap_le_rdist ..)

lemma Densely.unique (du : Densely U price u s) (dv : Densely U price v s) :
    Tendsto (fun i => rdist (u i) (v i) / price i) U (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun _ lt => .of_forall fun i =>
    lt.trans_le (div_nonneg (rdist_nonneg ..) (pos i).le), ?_⟩
  intro ε ep
  have p := Tendsto.add du dv
  rw [add_zero] at p
  obtain ⟨L,g⟩ := (eventually_curry_iff.mp (p.eventually (gt_mem_nhds ep))).exists
  filter_upwards [g] with i hi
  refine lt_of_le_of_lt ?_ hi
  rw [← add_div, rdist_comm (v i)]
  exact div_le_div_of_nonneg_right (rdist_triangle ..) (pos i).le

lemma Densely.same
    (h : Tendsto (fun i => rdist (u i) (v i) / price i) U (𝓝 0))
    (dv : Densely U price v s) :
    Densely U price u s := by
  have h' : Tendsto (fun x : Finset M × I => rdist (u x.2) (v x.2) / price x.2)
      (atTop.curry U) (𝓝 0) := by
    intro _ n
    rw [mem_map, mem_curry_iff]
    exact .of_forall fun _ => h n
  have p := h'.add dv
  simp_rw [add_zero, ← add_div] at p
  exact squeeze_zero (fun x => div_nonneg (rdist_nonneg ..) (pos _).le)
    (fun x => div_le_div_of_nonneg_right (rdist_triangle ..) (pos _).le) p

/-- Simultaneous density: through the product of spaces of lists, finitely
many gaps are small, and even finite joins are close. -/
lemma Densely.many {α : Type} {N : α → Type} {w : α → ∀ i, C i}
    {t : ∀ j, N j → ∀ i, C i} (d : ∀ j, Densely U price (w j) (t j)) (L : Finset α) :
    Tendsto (fun x : (∀ j, Finset (N j)) × I =>
      rdist (L.sup fun j => w j x.2) (L.sup fun j => (x.1 j).sup fun m => t j m x.2) /
        price x.2)
      (atTop.curry U) (𝓝 0) := by
  classical
  simp only [rdist, add_div]
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add ?_ ?_
  · refine Inspector.tending_sup L (fun _ => pos _) (fun j => ?_)
    have den := d j
    simp only [Densely] at den
    refine squeeze_zero (fun _ => div_nonneg (gap_nonneg ..) (pos _).le)
      (fun _ => div_le_div_of_nonneg_right (gap_le_rdist ..) (pos _).le) ?_
    have e : Tendsto (fun x : (∀ j, Finset (N j)) × I => (x.1 j, x.2)) (atTop.curry U)
        (atTop.curry U) := by
      intro _ h
      obtain ⟨K,g⟩ := eventually_atTop.1 (mem_curry_iff.mp h)
      rw [mem_map, mem_curry_iff]
      let k : ∀ j, Finset (N j) := Function.update (fun _ => ∅) j K
      filter_upwards [eventually_ge_atTop k] with k' hk
      exact g (k' j) (by simpa [k] using hk j)
    exact den.comp e
  · refine Inspector.tending_sup L (fun _ => pos _) (fun j => ?_)
    intro _ h
    rw [mem_map, mem_curry_iff]
    exact .of_forall fun k => Inspector.tended_by (k j) pos ((d j).point pos) h

end

open scoped Ac
variable {C : Ac.{0}} [Tensor C] {X : I → C}
  {S T : WireSys C} {v : ∀ i, S.pred (X i)} {s : M → ∀ i, S.pred (X i)}

private lemma emb_price (e : S.Emb T) {Y : C} (u : S.pred Y) (t : M → S.pred Y)
    (L : Finset M) :
    rdist (e u) (L.sup fun m => e (t m)) = rdist u (L.sup t) := by
  classical
  have p : e (L.sup t) = L.sup fun m => e (t m) := by
    induction L using Finset.induction_on with
    | empty => exact e.app_bot
    | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, e.app_sup, ih]
  simp only [← p, rdist, e.gap_app]

lemma Densely.emb (e : S.Emb T) :
    Densely U price (fun i => e (v i)) (fun m i => e (s m i)) ↔ Densely U price v s := by
  unfold Densely
  simp_rw [fun x : Finset M × I => emb_price e (v x.2) (fun m => s m x.2) x.1]

end OAI.NumberTheory.Langlands.LatticeModifications.Journey
