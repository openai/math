module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Inject

/-!
# Comparison by strict spans
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid

open Filter Topology
open scoped Ac

variable [GenericKit.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}
variable {Z : Zone X}

variable {a b : Auction C U Z}

lemma affordable
    (mass : ∀ i, a.c.mass i = b.c.mass i)
    (h : Tendsto (fun i => a.basis i / b.basis i) U.f (𝓝 1))
    {x : LotList X} (ha : a.c.Affordable U x) :
    b.c.Affordable U x := by
  obtain ⟨k,hk,t⟩ := ha
  refine ⟨k * (2 * b.s / a.s),
    mul_pos hk (div_pos (mul_pos (by norm_num) b.pos) a.pos), ?_⟩
  filter_upwards [t, h.eventually_le_const (show (1:ℝ) < 2 by norm_num)] with i hi le
  rw [← mass, mul_assoc]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [div_mul_eq_mul_div, mul_assoc, le_div_iff₀ a.pos, mul_comm (a.c.unit i)]
  exact (div_le_iff₀ (b.basis_pos _)).mp le

structure Arch (a b : Auction C U Z) where
  mid (i : I) : FB (C i)
  l (i : I) : Mor (mid i) (a.c.bundle i)
  r (i : I) : Mor (mid i) (b.c.bundle i)
  ls (i : I) : (l i).StrictMono
  rs (i : I) : (r i).StrictMono
  mass (i) : a.c.mass i = b.c.mass i
  ratio : Tendsto (fun i => a.basis i / b.basis i) U.f (𝓝 1)
  match_cut (d : Depth U) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ i in U.f, ∀ x ∈ Z.area i (d.t i), ∃ z,
      rdist (((gen _).map (l i)).push z) (a.c.cut i x) ≤ ε * b.c.mass i ∧
      rdist (((gen _).map (r i)).push z) (b.c.cut i x) ≤ ε * b.c.mass i

variable (g : Arch a b)

def Arch.base : Auction C U Z where
  c := {
    a.c with
    bundle := g.mid
    cut := fun i x => ((gen _).map (g.l i)).pull (a.c.cut i x)
  }
  s := a.s
  pos := a.pos
  valid := by
    refine ⟨a.valid.mass_le, a.valid.cut_le.imp fun k h => h.mono fun i hi x => ?_⟩
    change rk (((gen _).map (g.l i)).pull (a.c.cut i x)) ≤ _
    rw [← Glass.push_rk (g.ls i).gen, Mor.push_pull]
    exact (rk_mono inf_le_left).trans (hi x)

lemma Arch.near (d : Depth U) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ i in U.f, ∀ x ∈ Z.area i (d.t i),
      let z := g.base.c.cut i x
      rdist (((gen _).map (g.l i)).push z) (a.c.cut i x) ≤ ε * a.c.mass i ∧
      rdist (((gen _).map (g.r i)).push z) (b.c.cut i x) ≤ ε * b.c.mass i := by
  filter_upwards [g.match_cut d (ε/2) (half_pos hp)] with i hi x hx
  obtain ⟨v,hv,iv⟩ := hi x hx
  intro z
  have t : rdist z v ≤ ε / 2 * b.c.mass i := by
    have e := ((gen _).map (g.l i)).dist_pull_le (((gen _).map (g.l i)).push v) (a.c.cut i x)
    rw [(g.ls i).gen.pull_push] at e
    erw [rdist_comm]
    exact le_trans e hv
  rw [g.mass, show ε * b.c.mass i = ε/2*b.c.mass i + ε/2*b.c.mass i by ring]
  constructor
  · exact (rdist_triangle ..).trans
      (add_le_add ((((gen _).map (g.l i)).dist_push_le z v).trans t) hv)
  · exact (rdist_triangle ..).trans
      (add_le_add ((((gen _).map (g.r i)).dist_push_le z v).trans t) iv)

def Arch.left : Loupe g.base a where
  g i := Glass.along (g.ls i)
  ratio := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    change 1 = 1 * a.basis i / _
    rw [one_mul, div_self (a.basis_pos i).ne']
  fair _ := Iff.rfl
  near d _ hp := (g.near d hp).mono fun _ h x hx => (h x hx).1

def Arch.right : Loupe g.base b where
  g i := Glass.along (g.rs i)
  ratio := by
    refine g.ratio.congr' (Eventually.of_forall fun i => ?_)
    change _ / _ = 1 * a.basis i / _
    rw [one_mul]
  fair x :=
    ⟨affordable g.mass g.ratio,
      affordable (fun i => (g.mass i).symm) (by
        simpa only [inv_one, inv_div] using g.ratio.inv₀ one_ne_zero)⟩
  near d _ hp := (g.near d hp).mono fun _ h x hx => (h x hx).2

include g in
lemma Arch.clears [Serre.Available.{0}] [U.CI] {w} (h : a.Clears w) : b.Clears w :=
  g.right.clears (g.left.reflect g.l (fun _ => rfl) h)

end OAI.NumberTheory.Langlands.LatticeModifications.Mid
