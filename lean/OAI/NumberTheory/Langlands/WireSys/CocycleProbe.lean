module

public import OAI.NumberTheory.Langlands.WireSys.Root
public import OAI.NumberTheory.Langlands.CocycleBalance
import Mathlib.Tactic.Group

/-!
# Small cells detecting deck transformations

For a compact Lie group we choose a small positive-measure set W near the
identity (a `DeckProbe`). Suppose a label is shifted by a deck transformation,
and its W-cell is close to being defined over the base. Then the shift must
be trivial, by considering all positive powers and using NSS. We also prove
the version when we test a cross edge to an auxiliary base label instead of
a unary cell.
-/

@[expose] public section
noncomputable section

open OAI.MeasureTheory.Langlands

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac Topology
open Set Filter _root_.MeasureTheory Meter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

/-- Event detecting translation via testing all powers. -/
structure DeckProbe (W : Set G) : Prop where
  meas : MeasurableSet W
  pos : 0 < (haarProb G).real W
  test (g : G) :
    (∀ n : ℕ, ∃ x y, x * y ∈ W ∧ x * g ^ n * y ∈ W) → g = 1


theorem exists_probe (G : Type*) [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] : ∃ W : Set G, DeckProbe W := by
  obtain ⟨U, hU, nss⟩ := IsLie.nss_zpow G
  let f (p : G × G) := p.1 * p.2 * p.1⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  have hs : univ ×ˢ {(1 : G)} ⊆ f ⁻¹' interior U := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    obtain rfl : y = 1 := hy
    simpa [f] using mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨A, V, _, ho, hA, hV, tube⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (isOpen_interior.preimage hf) hs
  let r (p : G × G) := p.1⁻¹ * p.2
  have hr : Continuous r := by unfold r; fun_prop
  obtain ⟨B, C, hB, hC, b, c, m⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : G))) (isCompact_singleton (x := (1 : G)))
    (ho.preimage hr) (by simpa [singleton_prod_singleton, r] using hV)
  have aux (x y z : G) (h : x * y ∈ B ∩ C) (k : x * z * y ∈ B ∩ C) : z ∈ U := by
    have hv : (x * y)⁻¹ * (x * z * y) ∈ V := m (a := (x * y, _)) ⟨h.1, k.2⟩
    rw [show z = f (y, (x * y)⁻¹ * (x * z * y)) by unfold f; dsimp; group]
    exact interior_subset (tube ⟨hA (mem_univ y), hv⟩)
  refine ⟨B ∩ C, (hB.inter hC).measurableSet,
    ENNReal.toReal_pos ((hB.inter hC).measure_pos _ ⟨1, b rfl, c rfl⟩).ne' (measure_ne_top _ _), ?_⟩
  intro g hg
  apply nss
  rintro (n | n)
  · obtain ⟨x, y, h, k⟩ := hg n
    simpa using aux x y _ h k
  · obtain ⟨x, y, h, k⟩ := hg (n+1)
    rw [zpow_negSucc]
    exact aux _ _ _ k (by rwa [mul_inv_cancel_right])

variable {C : Ac} [Tensor C] {S T : WireSys C} {X Y : C}

/-- Shifts are detected over the base: if u is shifted in some intermediate
extension by all powers of g, then g is trivial. -/
def Locked (f : S.Emb T) (u : T.Label X G) : Prop :=
  ∀ {E : WireSys C} [E.Independent] [E.Attained] (d : S.Emb E) (e : E.Emb T),
    e.comp d = f →
    ∀ a, e.label a = u →
    ∀ g, (∀ n : ℕ, ∃ h : E.Emb E, h.comp d = d ∧ h.label a = a.shift (g ^ n)) → g = 1

private theorem Emb.overlap {x : T.pred Y} {f : S.Emb T}
    (h : T.Emb T) (he : h.comp f = f)
    {z : S.pred Y} (hx : dist x (f z) < rk x) : x ⊓ h x ≠ ⊥ := by
  intro hn
  have hb : dist x (h x) < rk x + rk x :=
    (dist_triangle x (f z) (h x)).trans_lt (add_lt_add hx (by
      rw [dist_comm, ← show h (f z) = f z from congrArg (fun k ↦ k.app z) he, h.dist_app]
      exact hx))
  rw [dist_eq_rdist, rdist, gap, gap, inf_comm (h x), hn, h.rk_app, T.rk_bot,
    sub_zero] at hb
  exact hb.false

private theorem Emb.pull_gap {E : WireSys C}
    (d : S.Emb E) (e : E.Emb T) (x : E.pred Y) {z : S.pred Y}
    (h : dist (e x) ((e.comp d) z) < rk (e x)) :
    dist x (d z) < rk x := by
  rwa [← e.dist_app, ← e.rk_app]

namespace DeckProbe
variable {W : Set G}

private theorem read_overlap (k : DeckProbe W)
    {A : Type*} [MeasurableSpace A]
    {p : T.Label Y A} {m n : T.Label Y G} {b c}
    (hb : p.Read m b) (hc : p.Read n c)
    (h : m.cell W ⊓ n.cell W ≠ ⊥) :
    ∃ a, b a ∈ W ∧ c a ∈ W := by
  by_contra! hn
  have he : b ⁻¹' W ∩ c ⁻¹' W = ∅ :=
    eq_empty_of_forall_notMem (fun a ha ↦ hn a ha.1 ha.2)
  rw [hb.cell_eq k.meas, hc.cell_eq k.meas, ← p.cell_inter (hb.measurable k.meas)
    (hc.measurable k.meas), he, cell_empty] at h
  exact h rfl

variable (k : DeckProbe W) (f : S.Emb T) (u : T.Label X G)
include k

theorem locked {z : S.pred X} (hx : dist (u.cell W) (f z) < rk (u.cell W)) :
    Locked f u := by
  rintro E _ _ d e rfl a rfl g hg
  apply k.test
  intro n
  obtain ⟨h, he, ha⟩ := hg n
  have hb : a.cell W ⊓ (a.shift (g ^ n)).cell W ≠ ⊥ := by
    rw [← ha]
    exact Emb.overlap h he (d.pull_gap e _ hx)
  obtain ⟨x, hx⟩ := k.read_overlap a.read_self (a.read_self.shift _) hb
  exact ⟨x, 1, by rw [mul_one, mul_one]; exact hx⟩

attribute [local instance 90] polishSpace_of_lc

theorem locked_left (v : S.Label Y G) {z : S.pred (X ⊗ₒ Y)}
    (hx : dist ((u.cross (f.label v)).cell W) (f z) < rk ((u.cross (f.label v)).cell W)) :
    Locked f u := by
  rintro E _ _ d e rfl a rfl g hg
  apply k.test
  intro n
  obtain ⟨h, he, ha⟩ := hg n
  let t := g ^ n
  rw [Emb.comp_label, ← e.label_cross] at hx
  have hv : h.label (d.label v) = d.label v := by rw [← Emb.comp_label, he]
  have hb : (a.cross (d.label v)).cell W ⊓ ((a.shift t).cross (d.label v)).cell W ≠ ⊥ := by
    have hr : h.label (a.cross (d.label v)) = (a.shift t).cross (d.label v) := by
      rw [h.label_cross, ha, hv]
    rw [← hr]
    exact Emb.overlap h he (d.pull_gap e _ hx)
  have hj := a.joint_cyl_lcyl (d.label v)
  have hs : (a.pair (d.label v)).Read ((a.shift t).cross (d.label v))
      (fun p ↦ p.1 * t * p.2⁻¹) := by
    rw [cross, cyl, push_shift]
    exact (hj.left.shift t).mul hj.right.inv
  obtain ⟨p, hp⟩ := k.read_overlap (a.read_cross _) hs hb
  exact ⟨p.1, p.2⁻¹, hp⟩

theorem locked_right (v : S.Label Y G) {z : S.pred (Y ⊗ₒ X)}
    (hx : dist (((f.label v).cross u).cell W) (f z) < rk (((f.label v).cross u).cell W)) :
    Locked f u := by
  rintro E _ _ d e rfl a rfl g hg
  apply inv_eq_one.mp
  apply k.test
  intro n
  obtain ⟨h, he, ha⟩ := hg n
  let t := g ^ n
  rw [Emb.comp_label, ← e.label_cross] at hx
  have hv : h.label (d.label v) = d.label v := by rw [← Emb.comp_label, he]
  have hb : ((d.label v).cross a).cell W ⊓ ((d.label v).cross (a.shift t)).cell W ≠ ⊥ := by
    have hr : h.label ((d.label v).cross a) = (d.label v).cross (a.shift t) := by
      rw [h.label_cross, ha, hv]
    rw [← hr]
    exact Emb.overlap h he (d.pull_gap e _ hx)
  have hj := (d.label v).joint_cyl_lcyl a
  have hs : ((d.label v).pair a).Read ((d.label v).cross (a.shift t))
      (fun p ↦ p.1 * (p.2 * t)⁻¹) := by
    rw [cross, lcyl, push_shift]
    exact hj.left.mul (hj.right.shift t).inv
  obtain ⟨p, hp, hq⟩ := k.read_overlap ((d.label v).read_cross _) hs hb
  exact ⟨p.1, p.2⁻¹, hp, by rw [inv_pow, mul_assoc, ← mul_inv_rev]; exact hq⟩

end DeckProbe

attribute [local instance 90] polishSpace_of_lc

theorem Locked.fix {f : S.Emb T} {u : T.Label X G} (k : Locked f u)
    {E : WireSys C} [E.Independent] [E.Attained]
    (d : S.Emb E) (e : E.Emb T) (he : e.comp d = f)
    {p : S.Label (X ⊗ₒ X) G} (hX : 0 < S.mass X)
    {a : E.Label X G} (ha : E.Splits X (d.label p) a) (hu : e.label a = u)
    (h : E.Emb E) (hd : h.comp d = d) :
    h.label a = a := by
  have ha' := ha.emb h
  rw [← Emb.comp_label, hd] at ha'
  obtain ⟨g, hg⟩ := ha.exists_shift ha' ((d.mass_eq X) ▸ hX)
  suffices g = 1 by rw [← hg, this, shift_one]
  apply k d e he a hu
  intro n
  induction n with
  | zero =>
    exact ⟨Emb.id E, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨l, ld, la⟩ := ih
    have ls : l.label (a.shift g) = (l.label a).shift g := push_shift ..
    exact ⟨l.comp h, by rw [Emb.comp_assoc, hd, ld],
      by rw [Emb.comp_label, ← hg, ls, la, shift_shift, pow_succ]⟩

end OAI.NumberTheory.Langlands.WireSys

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

universe v

attribute [local instance 90] polishSpace_of_lc

theorem Locked.descends {C : Ac.{v}} [Tensor C] {S T : WireSys C}
    [S.Independent] [S.Attained] [T.Independent] [T.Attained]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {f : S.Emb T} {X : C} {u : T.Label X G}
    (k : Locked f u) (eff : EffectiveTheorem.{v}) {p : S.Label (X ⊗ₒ X) G}
    (hp : S.Balanced X p) (hu : T.Splits X (f.label p) u) :
    f.range.HasLabel u := by
  have hv := (hu.isRoot_toHullLabel hp.pos).invariants_label eff hp _
    (k.fix _ _ (f.incl_comp_toHullLabel u) hp.pos hu.toHullLabel (Sub.HasLabel.incl_lift _))
  rw [← f.incl_comp_toHullLabel u, Emb.range_comp]
  exact ((f.hullLabel u).incl.hasLabel_image ..).mpr ⟨_,hv,Sub.HasLabel.incl_lift _⟩

end OAI.NumberTheory.Langlands.WireSys
