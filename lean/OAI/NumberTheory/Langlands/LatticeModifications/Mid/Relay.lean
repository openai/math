module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Expand
public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Arch
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# The canopy criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid

open CategoryTheory.Langlands

open Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
  {Z : Zone X}

open Stack

variable (a b : Auction C U Z)

def Covers (k : I → ℝ) (ε : ℝ) (i : I) (c : Canopy (a.c.bundle i) (b.c.bundle i)) : Prop :=
  c.SetUp (k i) ∧ ∀ t : ℝ, ε ≤ t → ∀ x ∈ Z.area i t,
    c.Shelter (a.c.cut i x) (b.c.cut i x) (ε * b.c.mass i)

structure Relay (k : I → ℝ) : Prop where
  pos (i) : 0 < k i
  mass (i) : a.c.mass i * k i = b.c.mass i
  ratio : Tendsto (fun i => a.basis i * k i / b.basis i) U.f (𝓝 1)
  covers (ε : ℝ) (hp : 0 < ε) : ∀ᶠ i in U.f, ∃ c, Covers a b k ε i c

variable {a b} {k : I → ℝ}

omit [∀ i, Subsingleton (Eval (C i))] in
lemma Covers.mono {i} {c} {ε η : ℝ} (h : Covers a b k ε i c) (le : ε ≤ η) : Covers a b k η i c := by
  refine ⟨h.1, ?_⟩
  intro t ht x hx
  obtain ⟨z,j,l⟩ := h.2 t (le.trans ht) x hx
  have := mul_le_mul_of_nonneg_right le (b.c.mass_pos i).le
  exact ⟨z,j.trans this,l.trans this⟩

omit [∀ i, Subsingleton (Eval (C i))] in
private lemma Relay.select [U.CI] (h : Relay a b k) :
    ∃ c : ∀ i, Canopy (a.c.bundle i) (b.c.bundle i),
    (∀ i, (c i).left.StrictMono) ∧ (∀ i, (c i).right.StrictMono) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, Covers a b k ε i (c i) := by
  let Q i := {c : Canopy (a.c.bundle i) (b.c.bundle i) //
    c.left.StrictMono ∧ c.right.StrictMono}
  have hne (i) : Nonempty (Q i) := by
    let X := a.c.bundle i
    let Y := b.c.bundle i
    let e := tBraid X Y
    let f := e.trans e.symm
    exact ⟨⟨⟨Y, X, X ⊗ₒ Y, f.hom, e.hom⟩,
      fun t => ((win t).iso f).hom_monic, fun t => ((win t).iso e).hom_monic⟩⟩
  obtain ⟨c, hc⟩ := U.saturation_nat
    (P := fun i n (c : Q i) => Covers a b k (1/(n+1)) i c.1) (by
      intro n
      filter_upwards [h.covers (1/(n+1)) (by positivity)] with i hi
      obtain ⟨c,p⟩ := hi
      exact ⟨⟨c,p.1.left,p.1.right⟩, fun m hm => p.mono (by gcongr)⟩)
  refine ⟨fun i => (c i).1, fun i => (c i).2.1, fun i => (c i).2.2, fun ε hp => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hp
  exact (hc n).mono fun _ p => p.mono hn.le

theorem Relay.clear [Serre.Available.{0}] [U.CI] (h : Relay a b k) {w} (p : a.Clears w) :
    b.Clears w := by
  obtain ⟨c,L,R,v⟩ := h.select
  have s := v 1 one_pos
  let u : Extra C U :=
    ⟨fun i => (c i).A, k, h.pos, s.mono fun _ x => x.1.cost⟩
  let z : Extra C U :=
    ⟨fun i => (c i).B, fun _ => 1, fun _ => one_pos, s.mono fun _ x => x.1.one⟩
  suffices g : Arch (expand a u) (expand b z) from
    descend _ z (g.clears ((widen a u).clears p))
      (fun _ => rfl) (s.mono fun _ x => x.1.drop)
  refine ⟨fun i => (c i).core, fun i => (c i).left, fun i => (c i).right, L, R,
    fun i => (h.mass i).trans (mul_one _).symm, ?_, ?_⟩
  · simpa only [expand_basis, z, mul_one] using h.ratio
  intro d ε hp
  obtain ⟨l,lh,m⟩ := d.macro'
  filter_upwards [m, v _ (lt_min lh hp)] with i hi hc x hx
  rw [show (expand b z).c.mass i = b.c.mass i from mul_one _]
  obtain ⟨y,hy,iy⟩ := hc.2 _ ((min_le_left ..).trans hi) _ hx
  have le := mul_le_mul_of_nonneg_right (min_le_right l ε) (b.c.mass_pos i).le
  exact ⟨y,hy.trans le,iy.trans le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mid
