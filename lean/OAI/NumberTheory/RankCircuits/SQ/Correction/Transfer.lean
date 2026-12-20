/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Correction.Curve

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Correction

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

namespace Label

variable (a : q.Label W X X') (b : q.Label W Y Y')

theorem cost_image (g : a.port.total ⟶ₕ b.port.total) (U : X.Sub) (V : Y.Sub)
    (u : G.R) (hu : ∀ s, (b.reading V s).leak (g.image (a.reading U s)) ≤ u) :
    b.cost V ≤ₐ[t.h.v] a.cost U + u := by
  have k := penalty_image q.nn g _ (a.legal_reading_at U) _ (b.legal_reading_at V) u hu
  unfold cost
  rtrop only [k, b.port.tiny_error]

def peek (U : X.Sub) (s : q.samples) := a.port.peek a.raw (a.sensor s) U

@[legal] theorem legal_peek : Legal (@peek G _ C _ H t W q) := by unfold peek; legal

theorem cost_map (g : a.port.Map b.port) (U : X.Sub) (V : Y.Sub)
    (h : ∀ s i, b.peek V s i ≤ (g i).image (a.peek U s i)) (hg : Legal g := by legal) :
    b.cost V ≤ₐ[t.h.v] a.cost U := by
  rw [← add_zero (a.cost U)]
  refine a.cost_image b (Hom.block g) U V 0 (fun s => ?_)
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  refine le_of_eq (Sub.leak_eq_zero.mpr ?_)
  change Sub.pi (b.peek V s) ≤ (Hom.block g).image (Sub.pi (a.peek U s))
  rw [Hom.image_block_pi (g := g) (U := a.peek U s)]
  exact Sub.pi_mono (h s)

variable [W.Sound]

theorem cost_cont {U V : X.Sub} (h : t.r.Tiny (V.leak U)) :
    a.cost V ≤ₐ[t.r.v] a.cost U := by
  let u := Scale.sum (fun _ : q.Idx => G.res t.bar * V.leak U)
  have hu : t.r.Tiny u := by
    unfold u; vfocus_sum; intro i
    rtrop only [t.bar_bounds,h]
  have k := a.cost_image a (Hom.id _) U V u (fun s => by
    have e : (Hom.id _).image (a.reading U s) = a.reading U s := by ext; simp [hx_mem]
    rw [e]
    exact a.port.read_leak a.raw _ V U (a.legal_sensor_at s))
  rtrop only [hu,k]

theorem tilt : a.raw.Tilt a.out where
  same_h := rfl
  same_r := rfl
  mod_gap U := by
    rw [mark_out, mark]
    rtrop only [a.mod_cost U]
  cont {U V} h := by
    have h₁ : t.r.Tiny (U.leak V) := by rtrop only [h, U.leak_le_delta V]
    have h₂ : t.r.Tiny (V.leak U) := by rtrop only [h, V.leak_le_delta U, U.delta_comm V]
    rw [mark_out, mark_out, mark, mark]
    rtrop only [a.cost_cont h₁, a.cost_cont h₂]

theorem peek_graphOver {a : q.Label W X X'} {b : q.Label W Y Y'}
    {f : X ⟶ₕ Y} {g : a.port.Map b.port} {s : q.samples}
    (h : Carries a.raw (a.sensor s) b.raw (b.sensor s) f g) (U : X.Sub) (i : q.Idx) :
    (a.prod b).peek (f.graphOver U) s i = (g i).graphOver (a.peek U s i) := by
  obtain ⟨f',sp,e⟩ := h.compat i
  change ((a.sensor s i).prod (b.sensor s i)).image
      ((a.raw ×ᵥ b.raw).red (q.prime i) (f.graphOver U)) =
    (g i).graphOver ((a.sensor s i).image (a.raw.red (q.prime i) U))
  rw [sp.graphOver, Hom.graphOver_eq_image, Hom.graphOver_eq_image, ← Hom.image_comp,
    ← Hom.image_comp]
  congr 1
  apply Hom.ext
  intro x
  simpa using Hom.congr e.symm x

theorem Compatible.cost_graphOver {a : q.Label W X X'} {b : q.Label W Y Y'}
    {f : X ⟶ₕ Y} (h : a.Compatible b f) (U : X.Sub) :
    (a.prod b).cost (f.graphOver U) =ₐ[t.h.v] a.cost U := by
  obtain ⟨g,hg⟩ := h
  have : Legal g := (hg (Classical.ofNonempty)).legal
  have upper := a.cost_map (a.prod b) (fun i => (Hom.id _).pair (g i)) U (f.graphOver U)
    (fun s i => by rw [peek_graphOver (hg s), Hom.graphOver_eq_image]; exact le_rfl)
  have lower := (a.prod b).cost_map a
    (fun i => Hom.fst _ (b.port.atPrime i)) (f.graphOver U) U
    (fun s i => by rw [peek_graphOver (hg s)]; exact ((g i).fst_image_graphOver _).ge)
  rtrop only [upper,lower]

variable [C.Compact]

theorem affordable (U : X.Sub) :
    t.r.Mod (a.out.d U) ↔ t.r.Mod (a.raw.d U) :=
  a.tilt.affordable U

theorem degree {U : X.Sub} (h : t.r.Mod (a.raw.d U)) :
    a.out.d U =ₐ[t.r.v] a.raw.d U - a.cost U := by
  have k := a.tilt.degree h
  rw [mark_out, mark] at k
  rtrop only [k]

theorem volume :
    a.out.vol =ₐ[t.r.v] a.raw.vol - a.cost ⊤ :=
  a.degree a.raw.mod_vol

theorem pole_affordable (f : X ⟶ₕ Y) :
    t.r.Mod (a.out.pole b.out f) ↔ t.r.Mod (a.raw.pole b.raw f) :=
  (a.out.pole_affordable b.out f).trans
    (((a.prod b).affordable f.graph).trans (a.raw.pole_affordable b.raw f).symm)

theorem pole_change {f : X ⟶ₕ Y} (hp : t.r.Mod (a.raw.pole b.raw f)) :
    a.out.pole b.out f =ₐ[t.r.v]
      a.raw.pole b.raw f + (a.prod b).cost f.graph - a.cost ⊤ := by
  have graph := (a.prod b).degree ((a.raw.pole_affordable b.raw f).mp hp)
  change a.out.vol - (a.prod b).out.d f.graph =ₐ[t.r.v]
    a.raw.vol - (a.prod b).raw.d f.graph + (a.prod b).cost f.graph - a.cost ⊤
  rtrop only [graph, a.volume]

theorem Compatible.pole {a : q.Label W X X'} {b : q.Label W Y Y'}
    {f : X ⟶ₕ Y} (h : a.Compatible b f) (hp : t.r.Mod (a.raw.pole b.raw f)) :
    a.out.pole b.out f =ₐ[t.r.v] a.raw.pole b.raw f := by
  have graph := h.cost_graphOver ⊤
  rw [Hom.graphOver_top] at graph
  rtrop only [graph, a.pole_change b hp]

end Label

end OAI.NumberTheory.RankCircuits.SQ.Correction
