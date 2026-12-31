module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Wave

/-!
# Insurance for the internal block charge

Raw lower bound target as interface for each block.
Clean via common rectangular reading. General via ticket
and kiosk, assuming `FruitLaw` (plate reading).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open _root_.MeasureTheory ProbabilityTheory Annuli Finset
open scoped BigOperators Classical

/-- A block with per-root rail, raw marker. Common rank and vertical units. -/
structure Rowboat (a : Arena) (I : Type) where
  u : ℝ
  σ : ℝ
  rail : I → ℝ → a.A
  mark : I → Score a.B
  d : I → I → ℝ
  δ : ℝ

variable {a : Arena} {I : Type} [Fintype I]

namespace Rowboat

variable (r : Rowboat a I)

def slits (θ : ℝ) (f : ℝ → ℝ) (x : I → a.C) : Prop :=
  ∀ i, (a.I.reader (r.mark i).grid).Reads (fun t => r.rail i (θ + f t)) (x i)

def area (ρ : ℝ) := Fintype.card I * (r.u*r.σ) * ρ

/-- Internal insurance for a given window. -/
def Insured (ρ T : ℝ) (N : ℕ) (f : ℝ → ℝ) (rate : ℝ) (w : PosReal) : Prop :=
  ∀ x : ℕ → I → a.C, (∀ k ∈ range N, r.slits (Baseline.shift T N k) f (x k)) →
    𝔼 k ∈ range N,
      (r.area ρ * r.δ * Baseline.shift T N k ^ 2 -
        2 * (w * waste (fun i => a.D.rect w (x k i)))) ≤
      r.area ρ * (rate - r.δ * m2 f)



structure Balanced (ρ T : ℝ) (w : PosReal) : Prop where
  height : 0 < r.σ
  width : 0 < r.u
  time : 0 ≤ T
  rho : 1 ≤ ρ
  row : 0 ≤ r.δ
  nn i j : 0 ≤ r.d i j
  sym i j : r.d i j = r.d j i
  sum i : ∑ j, r.d i j = r.δ
  rail i : Rail (r.rail i) (3*T) r.u
  mono i : Monotone (r.rail i)
  scalar (f : I → ℝ) : (∀ i, f i ∈ Set.Icc 0 (3*T)) →
    2 * (w * waste (fun i => a.H.rect w (r.rail i (f i)))) =
    (r.u*r.σ) * ρ * ∑ i, ∑ j, r.d i j * f i * f j

variable {r} {ρ T : ℝ} {w : PosReal}

lemma Balanced.area (h : r.Balanced ρ T w) : 0 ≤ r.area ρ := by
  have := h.height
  have := h.width
  have := zero_lt_one.trans_le h.rho
  unfold Rowboat.area
  positivity

lemma Balanced.matches_till [Nonempty I] (h : r.Balanced ρ T w)
    {B : Type} (π : I → B) (p : PlateRooms a B w) :
    (p.till r.rail π).Matches (Fintype.card I) r.d (r.u*r.σ) w ρ r.δ (3*T) :=
  ⟨by exact_mod_cast Fintype.card_pos,
    mul_pos h.width h.height, zero_lt_one.trans_le h.rho, w.prop,
    h.sym, h.nn, h.sum, h.scalar⟩

lemma Balanced.constant (h : r.Balanced ρ T w) {z : ℝ} (hz : z ∈ Set.Icc 0 (3*T)) :
    2 * (w * waste (fun i => a.H.rect w (r.rail i z))) = r.area ρ * r.δ * z^2 := by
  rw [h.scalar (fun _ => z) (fun _ => hz)]
  -- inner sums
  simp_rw [show ∀ i, ∑ j, r.d i j * z * z = r.δ * z * z by
    intro i; rw [← sum_mul, ← sum_mul, h.sum]]
  rw [sum_const, card_univ, nsmul_eq_mul, Rowboat.area]
  ring

lemma Balanced.clean_credit (h : r.Balanced ρ T w) {S : Score a.B}
    (hc : ∀ i, r.mark i = S) {f} (hf : Watt S.law f (m2 f))
    {θ : ℝ} (ht : ∀ t, θ + f t ∈ Set.Icc 0 (3*T)) {x} (hx : r.slits θ f x) :
    2 * (w * waste (fun i => a.D.rect w (x i))) =
      r.area ρ * r.δ * (θ^2 + m2 f) := by
  have reads (i) : (a.single S w).Reads (fun t => a.H.rect w (r.rail i (θ + f t)))
      (a.D.rect w (x i)) := by
    have := hx i
    rw [hc] at this
    exact a.reads_single this w
  rw [(reads_waste (x := fun t i => a.H.rect w (r.rail i (θ + f t))) reads).2,
    a.law_single, ← integral_const_mul, ← integral_const_mul]
  have := a.prob_score S
  simp_rw [fun t => h.constant (ht t)]
  rw [integral_const_mul, (hf.square θ).eqn]

lemma Balanced.insured_clean (h : r.Balanced ρ T w) {S : Score a.B}
    (hc : ∀ i, r.mark i = S) {f} (hf : Watt S.law f (m2 f))
    {N : ℕ} (hn : 0 < N) {rate} (hr : 0 ≤ rate)
    (ht : ∀ k ∈ range N, ∀ t, Baseline.shift T N k + f t ∈ Set.Icc 0 (3*T)) :
    r.Insured ρ T N f rate w := by
  intro x hx
  refine le_trans (expect_le_expect (g := fun _ => r.area ρ * (rate - r.δ * m2 f)) ?_)
    (by rw [expect_const ⟨0,mem_range.mpr hn⟩])
  intro k hk
  rw [h.clean_credit hc hf (ht k hk) (hx k hk)]
  linear_combination mul_nonneg h.area hr

end Rowboat


variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {Y : Type} [MetricSpace Y] [Zero Y]

namespace Kiosk

/-- Plate ingredients. -/
structure Fruit (k : Kiosk a K I Y) (g : I → Score a.B)
    (raw : I → ℝ → Y) {B : Type} (π : I → B) : Prop where
  eq_if i j : π i = π j → k.t.plate i = k.t.plate j
  onto : Function.Surjective π
  /-- Raw positive line sends. -/
  sees i (t) : 0 ≤ t → a.Q.Sends ((g i).scale t) (k.put (raw i t))
  centered y : displacement 0 (k.put y) = gaussianReal 0 (dist y 0 ^ 2).toNNReal

end Kiosk


/-- Plate reading from Tits geometry. -/
class FruitLaw : Prop where
  plate {a : Arena} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y : Type} [MetricSpace Y] [Zero Y] {I : Type} [Fintype I] [Nonempty I]
    {k : Kiosk a K I Y} {p h T raw C η D}
    (hk : k.Good p h T raw C η D) (hη : 0 ≤ η) (hC : 0 < C)
    {B : Type} {g} {π : I → B} (hf : k.Fruit g raw π)
    (w : PosReal) :
    ∃ p : PlateRooms a B w, p.Ready k.surge g π k.σ C η

namespace Kiosk

variable [CAT0 Y] [Nonempty I] (r : Rowboat a I) {B : Type} [Fintype B]

structure Supports (k : Kiosk a K I Y) (p : ℕ) (h T : ℝ)
    (raw : I → ℝ → Y) (H D η C : ℝ) (π : I → B) : Prop where
  δ : k.δ = r.δ
  u : k.u = r.u
  σ : k.σ = r.σ
  good : k.Good p h T raw C η D
  fruit : k.Fruit r.mark raw π
  advances : k.surge.Advances r.rail k.σ k.δ (3*T)
  eta : 0 < η
  cap : 0 < C
  outside i : ∑ j with π j ≠ π i, r.d i j ≤ 2 * H

variable {r} [FruitLaw] [BT.AptAPI.{0}]

theorem Supports.insured {k : Kiosk a K I Y} {p h T raw H D η C} {π : I → B}
    (s : Supports r k p h T raw H D η C π)
    {ρ w} (bal : r.Balanced ρ T w)
    (hw : r.σ * C * (3*T) ≤ (w:ℝ))
    {ε} (curve : (ρ - 1) * r.δ * (3*T)^2 ≤ ε)
    {R N} (m : Mesh R H D ε η C T N) {f} (hf : Clip f R η)
    {rate} (hr : 2 * (D + 2*ε) ≤ rate) :
    r.Insured ρ T N f rate w := by
  have : Nonempty B := ⟨π (Classical.arbitrary I)⟩
  obtain ⟨p,hp⟩ := FruitLaw.plate s.good s.eta.le s.cap s.fruit w

  rw [s.σ] at hp
  have o : p.Overlay r.rail r.d k.surge r.mark π (Fintype.card I)
      r.u r.σ r.δ ρ H D ε C η T := {
    u_pos := bal.width
    scale := bal.height
    row := bal.row
    rho := bal.rho
    count := rfl
    time := bal.time
    span := hw
    curve := curve
    rail := bal.rail
    mono := bal.mono
    matches_rail := bal.matches_till π p
    room := hp
    bounded := s.outside
    advances := by rw [← s.σ, ← s.δ]; exact s.advances
    quotes := by rw [← s.σ, ← s.u]; exact s.good.quotes
    rate := by
      rw [← s.δ, ← sub_nonneg]
      exact s.good.active.tolerance.le.trans
        (s.good.ticket.orders_allowed (Classical.arbitrary I)).2.1
    high := s.good.ticket.price_le
    variance := (Real.coe_toNNReal _ s.good.yy).trans_le s.good.ticket.yy_le }
  intro x hx
  exact (o.internal m hf (fun i hi => ⟨_, le_rfl, hx i hi⟩)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hr le_rfl) bal.area)

end Kiosk
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
