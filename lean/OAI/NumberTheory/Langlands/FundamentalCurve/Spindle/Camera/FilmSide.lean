module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmCall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SideLight
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ColCylinder
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotStage
import OAI.NumberTheory.Langlands.GradeRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Cylinder on film
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]

variable {v : Tree} {c : Col}
attribute [local instance_reducible] Sheet.tensor
namespace Camera

variable (a : Camera U Λ H)

lemma width (w : Tree) (i) : len C (w.eval (a.Y i)) = 1 :=
  ((a.spool w i).g.len_eq (len C)).trans (a.spool_size w i)

def tube (v) (x : a.cord w c) : a.cord (w.pair v) c :=
  fun i => Studio.cyl v (x i)

variable {a} {x : a.cord w c}

lemma Sound.tube (h : a.Sound x) (v) : a.Sound (a.tube v x) :=
  fun i => (a.spool_good _ i).reg_colCylinder (a.spool_good v i) (h i)

variable (t : Angle M U (w.pair v))

lemma tube_price (h : a.Sound x) (A) (i) :
    a.price t.beam A i (a.tube v x i) = a.price t.left.beam (sidelight A) i (x i) := by
  have k : (a.drum (w.pair v) c i).cash (a.tube v x i) =
      Matrix.fromBlocks ((a.drum w c i).cash (x i)) 0 0 0 := by
    have j := (a.spool_good w i).cash_colCylinder (a.spool_good v i) (h i)
    rw [a.width,one_smul] at j
    exact j
  rw [price,M.eval_comm,k]
  erw [M.eval_fromBlocks_zero (ι := a.slot w i) (κ := a.slot v i),map_zero,add_zero,a.aim_left,M.eval_comm]

lemma tube_call {A} (ha : A ∈ tests (w.pair v).channel) (l : Studio.leftOnly A)
    (i) (J : CutTilt (a.quay w c i)) (hJ : J.Uses (a.stake w c i)) (z) :
    ((a.drum (w.pair v) c i).price (a.aim t.beam A i)).call (J.refMap (Studio.cyl v)) z =
      ((a.drum w c i).price (a.aim t.left.beam (sidelight A) i)).call J z := by
  have hp := a.aim_pos t.beam ha i
  rw [a.aim_only t ha l] at hp ⊢
  have j := (a.spool_good w i).call_colCylinder (a.spool_good v i)
    (a.valid w i).sheet.inhabited (a.aim_pos t.left.beam (sidelight_pos ha) i) hp J hJ z
  rw [a.width,mul_one] at j
  exact j

lemma tube_size (i) :
    rk (a.tube v x i) = rk (x i) := by
  have z : rk (⊤ : Sb (v.eval (a.Y i))) = 1 :=
    ((len C).sb_top _).trans (a.width _ _)
  refine (Groove.ranks (c.af (tRight _) _).symm _).trans ?_
  rw [sizeTensor,z,mul_one]

namespace Harbor

variable [TensorRightExact D] [LengthComplete D]
variable {Z : D} (p : a.Harbor Z)

lemma through (v) (x : a.cord w c) :
    p.q (a.tube v x) = Studio.cyl v (p.q x) := p.pivot.cut_cyl v c x

variable [U.CI] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

open scoped Matrix.Norms.Elementwise

omit [TensorRightExact D] in
lemma climb (h : p.Flash x) (A) :
    Tendsto (fun i => a.price t.beam A i (a.tube v x i)) U.f
      (𝓝 ((p.film t.left c).deg (p.q x) (sidelight A))) := by
  simp only [tube_price t h.sound]
  exact h.price _ _

lemma cyl_reg (v) {K} (hk : p.reg w c K) :
    p.reg (w.pair v) c (Studio.cyl v K) := by
  classical
  obtain ⟨x,rfl,h⟩ := p.flash hk
  rw [← p.through]
  exact (p.via_value (h.sound.tube v) (still U 1) one_interior (p.climb _ h 1)).1

include p in
lemma cyl_size (v) {K} (hk : p.reg w c K) : rk (Studio.cyl v K) = rk K := by
  obtain ⟨x,rfl,-⟩ := p.flash hk
  rw [← p.through]
  exact tendsto_nhds_unique (p.rank _) ((p.rank x).congr fun i => (tube_size i).symm)

variable {K L : Studio.cut Z w c} {A : Test (w.pair v).channel}

lemma ticket_cyl (ha : A ∈ tests _) (l : Studio.leftOnly A)
    (hk : p.reg w c K) (hl : p.reg w c L) (m z) :
    p.ticket t A (Studio.cyl v K) (Studio.cyl v L) m z =
      p.ticket t.left (sidelight A) K L m z := by
  obtain ⟨x,rfl,h⟩ := p.flash hk
  obtain ⟨y,rfl,g⟩ := p.flash hl
  obtain b := p.cyl_reg v hk
  obtain d := p.cyl_reg v hl
  rw [← p.through] at b d
  rw [← p.through, ← p.through]
  refine tendsto_nhds_unique (p.ticket_limit t ha b d m z)
    ((p.ticket_limit t.left (sidelight_pos ha) hk hl m z).congr fun i => ?_)
  have j : (jaw (x i) (y i) m).Uses (a.stake w c i) := by simp [jaw,h.sound i,g.sound i]
  exact (tube_call t ha l i _ j _).symm

lemma spectator (ha : A ∈ tests _) (l : Studio.leftOnly A)
    (hk : p.reg w c K) (hl : p.reg w c L) (kl : K ≤ L) (z u : ℝ)
    (hu : ∀ B ∈ Set.Icc K L, p.reg w c B →
      (p.film t.left c).deg B (sidelight A) - z * rk B ≤ u)
    (B) (r : B ∈ Set.Icc (Studio.cyl v K) (Studio.cyl v L)) (g : p.reg (w.pair v) c B) :
    (p.film t c).deg B A - z * rk B ≤ u := by
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  obtain ⟨m,h⟩ := p.ticket_anchor t.left (sidelight_pos ha) hk hl kl hu he
  have j := p.ticket_dom t ha r g m z
  rw [p.ticket_cyl t ha l hk hl,p.cyl_size v hk] at j
  linear_combination h + j

lemma cyl_le [DecidableEq (w.pair v).channel] (hk : p.reg w c K) :
    (p.film t c).deg (Studio.cyl v K) 1 ≤
      (p.film t.left c).deg K (sidelight (1 : Test (w.pair v).channel)) := by
  obtain ⟨Y,hY,B,hB,e,l,r⟩ := sidelights (w := w) (v := v)
  have g := p.cyl_reg v hk
  rw [← r, ← e, map_add]
  refine (add_le_of_nonpos_right (p.nonpos t g hB)).trans ?_
  simpa only [zero_mul,sub_zero] using p.spectator t hY l hk hk le_rfl 0
    ((p.film t.left c).deg K (sidelight Y)) (by simp) _ ⟨le_rfl,le_rfl⟩ g

lemma cylinder (hk : p.reg w c K) (A) :
    (p.film t c).deg (Studio.cyl v K) A =
      (p.film t.left c).deg K (sidelight A) := by
  classical
  obtain ⟨x,rfl,h⟩ := p.flash hk
  have g := h.sound.tube v
  have j := (p.via_value g t one_interior (p.climb _ h 1)).2
  have b := p.cyl_le t hk
  rw [← p.through] at b ⊢
  have f := p.via_flash g t one_interior (by rw [b.antisymm j]; exact p.climb _ h 1)
  exact tendsto_nhds_unique (f.price t A) (p.climb _ h A)

end Harbor

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
