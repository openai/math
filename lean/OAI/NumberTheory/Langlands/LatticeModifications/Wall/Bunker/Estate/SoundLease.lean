module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flows

/-!
# Convexity, continuity, slack, and soundness
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open Pillar

variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {σ : Type}

namespace Estate
variable {E : B.Estate σ} {x y : σ → ℝ} {a b : B.Site → ℝ}
variable {i : B.I}

lemma weak_smul (h : E.weak x a) {t : ℝ} (ht : 0 ≤ t) : E.weak (t • x) (t • a) := by
  obtain ⟨i,d,rfl,h⟩ := h
  rw [← map_smul]
  apply weak_at
  rw [H_smul]
  exact (B.M i).special.gd.weak.smul_mem ht h

lemma hot_smul (h : E.hot x a) {t : ℝ} (ht : 0 < t) : E.hot (t • x) (t • a) := by
  obtain ⟨i,d,rfl,h⟩ := h
  rw [← map_smul]
  apply hot_at
  rw [H_smul]
  exact (B.M i).special.gd.positive.smul_mem ht h

lemma hot_nhds [Finite σ] (h : E.hot x a) : ∀ᶠ y in 𝓝 x, E.hot y a := by
  obtain ⟨i,d,rfl,h⟩ := h
  have p : Pattern (fun y => E.H i y d) :=
    ((Pattern.pi continuous_id).map (E.L i)).sub (.const _)
  exact (p.eventually h).mono fun y hy => hot_at hy

namespace Sound

open LinearAlgebra.Langlands

variable (s : E.Sound)
include s

lemma weak_zero : E.weak 0 0 := by
  let i := s.inhabited.some
  apply weak_hor (i := i)
  rw [map_zero]
  exact (B.M i).special.gd.weak.zero_mem

lemma weak_add (h : E.weak x a) (k : E.weak y b) :
    E.weak (x+y) (a+b) := by
  have := s.neBot
  obtain ⟨i, ⟨ha, wa⟩, hb, wb⟩ := ((s.eventually_weak h).and (s.eventually_weak k)).exists
  rw [← ha, ← hb, ← map_add]
  apply weak_at
  rw [H_add]
  exact (B.M i).special.gd.weak.add_mem wa wb

lemma addC_fee (d : B.Fee i) (c) :
    addC (B.fee i d) c = B.fee i (d + (c / B.depth i) • VDivR.scalar _) := by
  rw [map_add, s.fee_const]; rfl

lemma weak_shift (h : E.weak x a) (c) : E.weak x (addC a c) := by
  obtain ⟨i,d,rfl,h⟩ := h
  rw [s.addC_fee]
  apply weak_at
  rwa [H_shift]

lemma hot_shift (h : E.hot x a) (c) : E.hot x (addC a c) := by
  obtain ⟨i,d,rfl,h⟩ := h
  rw [s.addC_fee]
  apply hot_at
  rwa [H_shift]

lemma access_above_fee (h : E.Access i x) (ha : a ∈ B.costs) :
    ∃ d, a ≤ B.fee i d ∧ E.H i x d ∈ (B.M i).special.gd.positive := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨c,hc⟩ := s.bounded (B.costs.sub_mem ha (B.fee_mem i d))
  refine ⟨d + (c / B.depth i) • VDivR.scalar _, ?_, ?_⟩
  · rw [← s.addC_fee d c]
    exact fun z => sub_le_iff_le_add'.mp (hc z)
  · rwa [H_shift]

lemma carry (D : B.Ledger) (wx : E.wide x) (h : a ∈ B.costs) (y) :
    ∀ᶠ t : ℝ in atTop, ∃ b, (E.orchard D).Valid b ∧
      E.hot (t • x) b ∧ E.hot (y+t • x) (a+b) := by
  have := s.neBot
  obtain ⟨i,hx,ha⟩ := ((s.eventually_access wx).and (s.eventually_has h)).exists
  obtain ⟨d,w,p⟩ := s.access_above_fee hx B.costs.zero_mem
  obtain ⟨r,_,rr⟩ := p (E.H i y (B.rep i a))
  filter_upwards [eventually_gt_atTop r, eventually_gt_atTop 0] with t rt tpos
  refine ⟨t • B.fee i d, Orchard.Valid.smul ⟨B.fee_mem i _, fun _ => w⟩ tpos.le,
    hot_smul (hot_at p) tpos, ?_⟩
  rw [← ha, ← map_smul, ← map_add]
  apply hot_at
  rw [H_add, H_smul, add_comm]
  exact PointedCone.absorb_strict p rr rt

variable {D : B.Ledger} (p : D.Paid)
include p

lemma pay_zero (x) : (E.orchard D).pay x 0 = 0 := by
  let i := s.inhabited.some
  rw [← map_zero (B.fee i), s.pay p, invoice]
  exact (p.honest i).delta_self ..

lemma pay_delta (i x d e) :
    (E.orchard D).pay x (B.fee i d) +
        (D.crop i).delta (B.depth i) (E.L i x) d e =
      (E.orchard D).pay x (B.fee i e) := by
  rw [s.pay p, s.pay p]
  exact (p.honest i).delta_trans ..

lemma pay_shift (h : a ∈ B.costs) (x c) :
    (E.orchard D).pay x (addC a c) =
      (E.orchard D).pay x a + c * (E.orchard D).gross x := by
  obtain ⟨i,d,rfl⟩ := s.mem_costs.mp h
  rw [s.addC_fee, ← s.pay_delta p _ _ d,
    (p.honest i).delta_scalar, mul_div_cancel₀ _ (s.positive i).ne', s.gross p i]

lemma gross_smul (t : ℝ) (x) :
    (E.orchard D).gross (t • x) =
      t^(E.orchard D).dim * (E.orchard D).gross x := by
  let i := s.inhabited.some
  rw [s.gross p i, s.gross p i, map_smul, (p.honest i).gross_smul, p.dim]
  rfl

lemma gross_continuous [Finite σ] : Continuous (E.orchard D).gross := by
  let i := s.inhabited.some
  rw [funext (s.gross p i)]
  exact (p.honest i).continuous_gross ((Pattern.pi continuous_id).map (E.L i))

lemma pay_model_continuous {X : Type*} [TopologicalSpace X] {x : X → σ → ℝ}
    {d : X → B.Fee i} (px : Pattern x) (pd : Pattern d) :
    Continuous (fun y => (E.orchard D).pay (x y) (B.fee i (d y))) := by
  simp only [s.pay p]
  exact (p.honest i).continuous_delta _ (px.map (E.L i)) (.const _) pd

lemma pay_continuous [Finite σ] (h : a ∈ B.costs) :
    Continuous (fun x => (E.orchard D).pay x a) := by
  obtain ⟨_,_,rfl⟩ := s.mem_costs.mp h
  exact s.pay_model_continuous p (Pattern.pi continuous_id) (.const _)

/-- Raise on this stage. -/
lemma raise {d} (h : E.H i x d ∈ (B.M i).special.gd.weak)
    (k : E.Access i x) {ε : ℝ} (hε : 0 < ε) :
    ∃ d', E.H i x d' ∈ (B.M i).special.gd.positive ∧
      B.fee i d ≤ B.fee i d' ∧ B.fee i d' ≤ addC (B.fee i d) ε ∧
      |(E.orchard D).pay x (B.fee i d') - (E.orchard D).pay x (B.fee i d)| < ε := by
  obtain ⟨e, ge, he⟩ := s.access_above_fee k (B.fee_mem i d)
  obtain ⟨c,hc⟩ := s.bounded (B.fee_mem i (e-d))
  let f (t : ℝ) := d + t • (e-d)
  have pc : Pattern f := (Pattern.const d).add ((Pattern.const _).smul continuous_id)

  let g d := (E.orchard D).pay x (B.fee i d)
  have gc : Continuous (g ∘ f) := s.pay_model_continuous p (.const x) pc
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 ∧ t*c < ε ∧ |g (f t) - g d| < ε := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (gt_mem_nhds zero_lt_one).and <|
      ((continuous_id.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa)).and
      ((gc.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (by simpa [f,g]))
  obtain ⟨t, ht, lt, small, b⟩ := (eventually_mem_nhdsWithin.and ev).exists
  change 0 < t at ht
  refine ⟨f t, ?_, ?_, ?_, b⟩
  · have eqn : E.H i x (f t) = t • E.H i x e + (1-t) • E.H i x d := by
      simp only [f, H, map_add, map_smul, map_sub, smul_sub, sub_smul, one_smul]
      abel
    rw [eqn]
    exact PointedCone.add_mem_algInterior
      ((B.M i).special.gd.positive.smul_mem ht he)
      ((B.M i).special.gd.weak.smul_mem (sub_nonneg.mpr lt.le) h)
  · dsimp only [f]; rw [map_add, map_smul, map_sub]
    exact le_add_of_nonneg_right (smul_nonneg ht.le (sub_nonneg.mpr ge))
  · dsimp only [f]; rw [map_add, map_smul]
    intro z
    exact add_le_add_right ((mul_le_mul_of_nonneg_left (hc z) ht.le).trans small.le) _

theorem sound [Finite σ] : (E.orchard D).Sound where
  wide_add := s.wide_add
  wide_smul := s.wide_smul
  const_mem := s.const_mem
  bounded h := by
    obtain ⟨c,hc⟩ := s.bounded h
    exact ⟨c, WithTop.coe_lt_top c, hc⟩
  mem := weak_mem
  weak_zero := s.weak_zero
  weak_add := s.weak_add
  weak_smul h k := weak_smul h k
  weak_shift := s.weak_shift
  hot_weak := hot_weak
  hot_shift := s.hot_shift
  hot_smul h k := hot_smul h k
  hot_nhds := hot_nhds
  gross_nonneg := s.gross_nonneg p
  gross_continuous := s.gross_continuous p
  pay_zero := s.pay_zero p
  pay_shift := s.pay_shift p
  pay_continuous := s.pay_continuous p
  hot_raise w h _ hε := by
    have := s.neBot
    obtain ⟨_, ⟨ha, hw⟩, acc⟩ := ((s.eventually_weak h).and (s.eventually_access w)).exists
    obtain ⟨_, hd, hs⟩ := s.raise p hw acc hε
    rw [← ha]
    exact ⟨_, hot_at hd, hs⟩
  carry w _ h := s.carry D w h

end Sound
end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
