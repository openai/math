module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
public import OAI.NumberTheory.Langlands.WaterwayChime
public import OAI.NumberTheory.Langlands.Reservoir.Deckhand
public import OAI.NumberTheory.Langlands.Reservoir.Pier
public import OAI.NumberTheory.Langlands.Bay
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PierLaw
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.SeqMap
import OAI.NumberTheory.Langlands.PriceCuts

/-! Fixed-width voyage essentials and sound seeds. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open _root_.CategoryTheory TriCat DG
open LatticeModifications PIT Bench
open Price Filter Topology
open scoped Real

variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

variable {E : DGCat.{0}} [Stable E] {y : (H.grove.seeds eff).Rep E.Obj}
  {Q : Price E.triCat} {w : ℝ}

lemma anchor_cost (r : Rivet y) (k : H.Oar)
    (s : Breakwater (C := E.triCat) y w) (pos : 0 < w)
    {x : (G).Obj} {p t} (ht : 0 ≤ t) (short : t < 1/2)
    (hx : Q.Icc (p-t) (p+t) (y.obj x))
    {d} (hd : 0 < d) {f} (hf : Anchor d x f) :
    Q.cost (y.map f) ≤ (2 * Q.mass (y.obj x) / (Real.cos (π*t) * w)) * d := by
  have hc : 0 < Real.cos (π*t) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc pos)]
  obtain h|h := le_total d w
  · obtain ⟨T, q, bq⟩ := s d hd h x
    have hz := bq.charge r k s hd h (P := Q) (p := p-1/2) (by
      filter_upwards [lt_mem_nhds (show p+t-1 < p-1/2 by linarith),
        gt_mem_nhds (show p-1/2 < p-t by linarith)] with a ha ha'
      exact ⟨hx.1 ha', Q.low_mono hx.2 (by change _ < _ at ha; linarith)⟩)
    have i := (bq.chain k).icc hx
    have m := (Q.cos_mass_le ht short i)
    rw [hz, turnRe_smul] at m

    have n := mul_le_mul_of_nonneg_left (Q.turnRe_le_mass p (y.obj x))
      (div_nonneg hd.le pos.le)
    simp only [div_mul_eq_mul_div] at n m
    have l := (le_div_iff₀ pos).mp (m.trans n)
    have v := (bq.cuff k hf).cost_upper Q
    nlinarith only [l, mul_le_mul_of_nonneg_right v (mul_pos hc pos).le]
  · refine mul_le_mul ?_ (show Real.cos (π*t) * w ≤ d from
        (mul_le_of_le_one_left pos.le (Real.cos_le_one _)).trans h)
        (mul_pos hc pos).le (mul_nonneg (by norm_num) (Q.mass_nonneg (y.obj x)))
    rw [two_mul]
    exact Q.mass_triangle_right (coneObj_ext ..)

set_option backward.isDefEq.respectTransparency.types false in
lemma Deckhand.cost_ripple {s : Performance E H.thread} (e : Deckhand y s)
    (h : River.Sea Q s)
    (r : Rivet y) (k : H.Oar)
    (br : Breakwater (C := E.triCat) y w) (pos : 0 < w)
    {x : (G).Obj} {p t} (ht : 0 ≤ t) (short : t < 1/2)
    (hx : Q.Icc (p-t) (p+t) (y.obj x))
    {d} (hd : 0 < d) {a} {f : Mor a a} (hf : R.Rock U f d) :
    Q.cost (s.ripple f (y.obj x)) ≤
      (2 * Q.mass (y.obj x) / (Real.cos (π*t) * w)) * d := by
  obtain ⟨g, hg, eq⟩ := e.splash_rock x hf
  have u := h.display hf.wt₁
  have hx' : Q.Icc (p-t) (p+t) (y.obj (Hedge.loaded x a)) :=
    ⟨fun _ l => Q.high_iso (u.high (hx.1 l)) (e.iso x a),
      Q.low_iso (u.low hx.2) (e.iso x a)⟩
  have v := anchor_cost r k br pos ht short hx' hd hg
  rw [← Q.mass_iso (e.iso x a), u.mass] at v
  exact (Q.cost_square eq).symm.le.trans v

end OAI.NumberTheory.Langlands.Reservoir

end
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open LatticeModifications PIT Bench DG _root_.CategoryTheory Filter
open River

variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

variable {κ : Type} {L : Lab κ} {V : L.Venue} {w : Width}
 {s : Performance V.C H.thread} {y : (H.grove.seeds eff).Rep V.C.Obj}
 [Serre.Available.{0}] [Brew]

/-- Voyage essentials: venue all tube prices, Sound carrier (Bay), tiny charged
seeds, width companions at all smaller widths, and panel preparation. -/
structure Flotilla (w : Width) (V : L.Venue) (s : Performance V.C H.thread)
    (y : (G).Rep V.C.Obj) : Prop where
  bay : Bay V s
  still : Still s w
  breakwater : Breakwater (C := V.C.triCat) y w
  sails : Sails w y
  rivet : Rivet y
  deck : Nonempty (Deckhand y s)
  oar : Nonempty H.Oar
  tiny (x : (G).Obj) : ∃ z ∈ L.tube, (V.P.price z).Icc (-(1/4)) (1/4) (y.obj x)

namespace Flotilla
variable (h : Flotilla w V s y)
include h

lemma little (x : (G).Obj) :
    ∃ z ∈ L.tube, (V.P.price z).Ioc (-(1/2)) (-(1/2)+1) (y.obj x) :=
  let ⟨z, hz, r⟩ := h.tiny x
  ⟨_, hz, r.1 (by norm_num), (V.P.price z).low_mono r.2 (by norm_num)⟩

lemma sound (x : (G).Obj) : Sound V s (y.obj x) := by
  obtain ⟨z, hz, r⟩ := h.tiny x
  exact h.bay.sound hz ⟨_, fun d =>
    h.deck.some.cost_ripple (h.bay.sea hz) h.rivet h.oar.some h.breakwater w.property
      (p := 0) (t := 1/4) (by norm_num) (by norm_num) (x := x) (by simpa using r) d.property (R.bell U d).rock⟩

def seed : (G).Rep h.bay.veneer.C.Obj where
  obj x := ⟨_, h.sound x⟩
  map f := y.map f

end Flotilla
end OAI.NumberTheory.Langlands.Reservoir
end
