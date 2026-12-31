module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wake
import OAI.NumberTheory.Langlands.LatticeModifications.Convex
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Income test at a scalar height

It suffices to earn arbitrarily close to a target at one positive step,
for each positive scalar height. No continuity wrt the step or relation
between different steps is required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Filter Topology

variable {X : Type*} {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

def Glow (P : Surface X A) (D : Set X) (c r : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t * r ≤ clip (P.env D fun _ => c) ⊥ t

variable {P : Surface X A} {D : Set X} [TopologicalSpace X]

lemma Glow.high {r b c : ℝ} (g : Glow P D b r)
    (bot : rk (⊥ : A) = 0) (rich : P.Rich D) (o : IsOpen D)
    (hbc : b < c) :
    (c-b)*r ≤ rk (P.env D fun _ => c) := by
  let f z := P.env D fun _ => z
  have forms z := rich.forms (Soft.const o z)
  have path : IsOfferPath f :=
    ⟨fun _ _ _ _ => trivial, fun z _ _ hs => ((forms z).lower hs).eq (forms _)⟩
  obtain ⟨t, ht, earn⟩ := g
  have sc := (path.convexOn_gap ⊥).slope_mono_adjacent trivial trivial (sub_lt_self b ht) hbc
  rw [path.gap_sub ⊥ trivial (sub_lt_self b ht).le, sub_sub_cancel] at sc
  have m : r ≤ clip (f b) ⊥ t / t := (le_div_iff₀' ht).mpr earn
  calc
    _ ≤ gap (f c) ⊥ - gap (f b) ⊥ := (le_div_iff₀' (sub_pos.mpr hbc)).mp (m.trans sc)
    _ ≤ gap (f c) ⊥ := sub_le_self _ (gap_nonneg _ _)
    _ = rk (f c) := by simp [gap,bot]

lemma glow_height
    (bot : rk (⊥ : A) = 0) (rich : P.Rich D) (o : IsOpen D)
    {r : ℝ}
    (earn : ∀ c : ℝ, 0 < c → ∀ x < r, Glow P D c x) :
    ∀ c : ℝ, 0 < c → c * r ≤ rk (P.env D fun _ => c) := by
  intro c hc
  have lim : Tendsto (fun b => (c-b)*(r-b)) (𝓝[>] (0:ℝ)) (𝓝 (c*r)) := by
    have ct : Continuous (fun b => (c-b)*(r-b)) := by fun_prop
    simpa using (ct.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)]
    with b (hb : 0 < b) (hbc : b < c)
  exact (earn b hb _ (sub_lt_self r hb)).high bot rich o hbc


open AG Wall Insertion

/-- A loss tolerance: based on common auction factor. -/
structure Margin (δ r prize : ℝ) (n : ℕ) : Prop where
  pos : 0 < δ
  ok : 0 ≤ 1 - δ - δ^2
  le : (1 + 2*δ) * r ≤ (1 - δ - δ^2)^n * prize

lemma margin {r prize : ℝ} (h : r < prize) (n : ℕ) : ∃ δ, Margin δ r prize n := by
  have cf : Continuous (fun δ : ℝ => (1 - δ - δ^2)^n * prize - (1+2*δ)*r) := by fun_prop
  have cg : Continuous (fun δ : ℝ => 1 - δ - δ^2) := by fun_prop
  have hf := (cf.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa))
  have hg := (cg.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simp))
  obtain ⟨δ, hd, hp, hq⟩ :=
    ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      ((hf.and hg).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,hd,hq.le,(sub_pos.mp hp).le⟩

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Farm O} {K : Type*} [Fintype K] {p : Y.Print K}
  {B : Type*} [Lattice B] [Ranked B] [Lowers B] [OrderBot B]
  {Q : Surface X B} {w : Ward Y X}

lemma glow
    (rich : P.Rich D)
    (up : w.Upper Q D) (att : w.Attests D)
    {κ cap v}
    (hk : 0 < κ)
    (paid : w.PaidUpThrough Q D cap)
    (valid : p.Valid κ w.L cap) (award : p.Award κ w.C w.L v)
    {c r δ m}
    (tolerance : Margin δ r (w.σ * v) w.C.dim)
    (cap_le : ∀ x ∈ D, w.fee cap x ≤ c)
    (ceiling : ∀ x ∈ D, w.fee p.top x + m ≤ c)
    (earned : ∀ k, (p.roast D w m).Earns P Q k δ (w.depth * κ) c)
    {E} (deliver : P.Covers (P.env E fun _ => c) (p.roast D w m).hall fun _ => c) :
    Glow P E c r := by
  have hd := tolerance.pos
  have he := up.depth_pos
  refine ⟨raise δ (w.depth * κ), by unfold raise; positivity, ?_⟩
  let s := p.roast D w m
  have low (x) (hx : x ∈ s.hall) : w.fee p.top x + m ≤ c := ceiling _ (s.halls hx)
  have hr : P.Rich s.hall := rich.subset s.halls
  have gd := valid.good up.toReady att low
  have le : P.env s.hall s.top ≤ P.env E fun _ => c :=
    (hr.forms gd.soft).le (deliver.down gd.bounds)
  apply le_trans _ (clip_mono_left le ⊥ _)

  apply le_trans _ (Farm.Print.guarantee valid award up.toReady att up.rich paid
    cap_le hd.le tolerance.ok m hr low earned)
  calc
    _ = δ * (w.depth * κ) * ((1 + 2*δ) * r) := by unfold raise; ring
    _ ≤ δ * (w.depth * κ) * _ := mul_le_mul_of_nonneg_left tolerance.le (by positivity)
    _ = _ := by ring

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
