module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parity
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid
import OAI.Combinatorics.Langlands.GapSup

/-!
# Remote greedy

Work on remote cuts. For any fixed tier we want to be able to price leaflets
(remote cuts playing the role of individual samples), even in lists, at
a given accuracy. We appeal to an addition test through lag on such a list,
after the list has been chosen (`addition`). Thus we get the ordinary Upper
bound for lists of leaflets.

So we can use the ordinary greedy argument. And if we have rallies, so
hitting the leaflets suffices to actually hit, then we win.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter _root_.Topology Supply

variable {I : Type} {U : UFrame I}

namespace Ordinary
variable {X : I → Type} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)]
  [∀ i, OrderBot (X i)]
  {p d d' : I → ℝ} {v : ℝ} {t : ∀ i, ℕ → Set (X i)}

theorem Upper.parity (h : Upper U p d v t)
    (pos : ∀ i, 0 < d' i)
    (lim : Tendsto (fun i => d i / d' i) U.f (𝓝 1)) :
    Upper U p d' v t := by
  intro n C hc ε he
  have e : (v + ε / 2) * 1 < v + ε := by linarith
  filter_upwards [h n (C * 2) (by positivity) _ (half_pos he),
    lim.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    (lim.const_mul _).eventually (gt_mem_nhds e)] with i b l u N R ht budget

  have le : d' i ≤ 2 * d i := by linarith only [(lt_div_iff₀ (pos i)).mp l]
  rw [← mul_div_assoc, div_lt_iff₀ (pos i)] at u
  exact (b N R ht (budget.trans ((mul_le_mul_of_nonneg_left le hc.le).trans_eq
    (mul_assoc ..).symm))).trans u.le

end Ordinary

namespace Mission

open Combinatorics.Langlands

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p}
  {y : ℕ → S.QuakeShape}

/-- Test the addition itself through lag, on a list fixed at a year. -/
theorem addition {W : WireSys B.N} {x : Mission W o l y} (h : x.Valid)
    {w : Sigils} {N : ℕ} (R : Fin N → B.Cuts S W w)
    (Y : Fin N → x.I → o.Cuts S w)
    (t : x.I → Set (o.Cuts S w)) {a e : ℝ}
    (cheap : ∀ᶠ j in x.U.f, ∀ y : Fin N → _, (∀ k, y k ∈ t j) →
      rk (Finset.univ.sup y) ≤ a)
    (each : ∀ k, ∀ᶠ j in x.U.f, Y k j ∈ t j ∧ gap (x.lift (R k) j) (Y k j) ≤ e) :
    rk (Finset.univ.sup R) ≤ a + N * e := by
  have sum (s : Finset (Fin N)) :
      x.Shadow (s.sup R) (fun j => s.sup fun k => x.lift (R k) j) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sup_empty]
      exact h.bot
    | @insert k s _ ih =>
      simp only [Finset.sup_insert]
      exact h.sup (h.lift_rel _) ih
  apply le_of_tendsto (h.rank (sum _))
  filter_upwards [cheap, eventually_all.mpr each] with j c h
  exact (sub_le_iff_le_add'.mp (sub_rk_le_gap ..)).trans
    (add_le_add (c _ fun k => (h k).1)
      ((gap_sup ..).trans ((Finset.sum_le_sum fun k _ => (h k).2).trans_eq (by simp))))

namespace Run

variable {T : I → WireSys B.N}

/-- Leaflets by year and tier, each offering actual samples. -/
abbrev Tray (r : Run T o l y) (w : I → Sigils) :=
  ∀ i, ℕ → B.Cuts S (T i) (w i) → ((r i).I → o.Cuts S (w i)) → Prop

variable {r : Run T o l y} {w : I → Sigils}

def sales (D : r.Tray w) (i : I) (n : ℕ) : Set (B.Cuts S (T i) (w i)) :=
  {d | ∃ a, D i n d a}

def Stays (U : UFrame I) (D : r.Tray w) (x : Bid S T w) : Prop :=
  ∃ n, ∀ᶠ i in U.f, x i ∈ sales D i n

variable [VelocityKit.{0}]

structure Leaflets (r : Run T o l y) (U : UFrame I) {w : I → Sigils} (D : r.Tray w) :
    Prop where
  mono i : Monotone (sales D i)
  price n : ∃ m, ∀ ε > (0 : ℝ), ∀ᶠ i in U.f, ∀ d a, D i n d a → ∀ᶠ j in (r i).U.f,
    a j ∈ Terrain.rects o ((r i).terrain j) (w i) m ∧
      gap ((r i).lift d j) (a j) ≤ ε * (w i).mass
  rallies : r.Rallies U w (Stays U D)

variable {t : Terrain l y} {A : Badges} {z : I → Badge → ℕ}
  {D : r.Tray (fun i => A.withZoom (z i))}

lemma Valuable.upper_leaflets (h : r.Valuable U t z A) (s : r.Leaflets U D) :
    Ordinary.Upper U (fun i => (A.withZoom (z i)).mass)
      (t.parity B.gears U z A).d (t.parity B.gears U z A).v (sales D) := by
  let w i := A.withZoom (z i)
  let f := t.parity B.gears U z A
  have u : Ordinary.Upper (r.during U) (fun j => (w j.1).mass)
      (fun j => f.d j.1) f.v (fun j => Terrain.rects o (r.site j) (w j.1)) := by
    apply Ordinary.Upper.parity _ (fun _ => f.pos _) h.toLive.parity
    unfold fee cap
    dsimp only
    rw [funext (Terrain.prize_unit _ _ _ _ _)]
    exact ((Terrain.paid_iff o).mp h.paid).1
  intro n C c ε e
  obtain ⟨m,p⟩ := s.price n
  have pos := div_pos (half_pos e) c
  filter_upwards [U.eventually_bind.mp (u m C c _ (half_pos e)), h.works, p _ pos]
    with i b v g N R hr budget
  choose a ha using hr
  have earn : rk (Finset.univ.sup R) ≤ (f.v + ε / 2) * f.d i + N * (ε/2/C * (w i).mass) :=
    addition v R a _ (b.mono fun _ h y mem => h N y mem budget) (fun k => g _ _ (ha k))
  have cost : ε/2/C * (N * (w i).mass) ≤ ε/2 * f.d i := by
    calc
      _ ≤ ε/2/C * (C * f.d i) := mul_le_mul_of_nonneg_left budget pos.le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ c.ne']
  change _ ≤ (f.v + ε) * f.d i
  linarith only [earn,cost]

theorem Valuable.prospers (h : r.Valuable U t z A) [U.CI] (s : r.Leaflets U D) :
    ∃ x, r.Wins U t z A x := by
  let f := t.parity B.gears U z A
  have mass : ∃ C > 0, ∀ᶠ i in U.f, (A.withZoom (z i)).mass ≤ C * f.d i := by
    obtain ⟨c,c₀,k⟩ := Terrain.cap_mass_le o h.valid
    have pos := zero_lt_one.trans_le c₀
    refine ⟨c * 2, by positivity, (r.down U).eventually_iff.mp ?_⟩
    filter_upwards [k, h.toLive.parity.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
      with j g u
    have e := (div_lt_iff₀ (f.pos j.1)).mp u
    rw [mul_assoc]
    exact g.trans (mul_le_mul_of_nonneg_left e.le pos.le)
  obtain ⟨x,hx⟩ := (h.upper_leaflets s).exists_valid (.of_forall s.mono)
    (.of_forall fun _ => Sigils.mass_pos _) (.of_forall f.pos) mass
    (.of_forall fun i => (T i).rk_bot.ge)
  refine ⟨x, h.toLive.win_parity.mpr ⟨(r.holds_iff ..).mp ?_,hx.fits⟩⟩
  refine s.rallies x ?_ _ (h.works.takes x)
  rintro d - ⟨n,k⟩ ε e
  filter_upwards [k,hx.hits n ε e] with _ a b using b _ a

end Run
end Mission
end OAI.NumberTheory.Langlands.LatticeModifications
