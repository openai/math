module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmQuiet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Quay
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotOps
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-!
# Column split after relaxation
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
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)

variable {c d : Col}

lemma q_tie (x : a.cord w c) (y : a.cord w d) :
    p.q (a.tie x y) = (p.q x).prod (p.q y) :=
  (p.pivotAt w c).cut_prod (p.pivotAt w d) x y

variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

variable {K : Studio.cut Z w c} {L : Studio.cut Z w d}

open scoped Matrix.Norms.Elementwise

lemma price_factors (hk : p.reg w (c.plus d) (K.prod L)) :
    p.reg w c K ∧ p.reg w d L ∧ ∀ (t : Angle M U w), ∀ A ∈ tests w.channel,
      (p.film t (c.plus d)).deg (K.prod L) A ≤ (p.film t c).deg K A + (p.film t d).deg L A := by
  classical
  obtain ⟨v,e,h⟩ := p.flash hk
  obtain ⟨x,y,f,g⟩ := untie v
  have qx := congrArg p.q f
  have qy := congrArg p.q g
  rw [p.q_inf,e,p.q_tie,p.q_tie,p.q_top,p.q_bot,← Sb.prod_inf,inf_top_eq] at qx
  rw [p.q_sup,e,p.q_tie,p.q_tie,p.q_top,p.q_bot,← Sb.prod_sup,sup_bot_eq] at qy
  have xK : p.q x = K := by simpa using congrArg bip.fst.push qx.symm
  have yL : p.q y = L := by simpa using congrArg bip.snd.push qy.symm
  have ht := a.sound_top w c
  have hb := a.sound_bot w d
  have m := ht.tie hb
  have i := h.sound.inf m
  have j := h.sound.sup m
  rw [f,sound_tie] at i
  rw [g,sound_tie] at j
  have price (t : Angle M U w) {A} (hA : A ∈ tests w.channel) (l) :
      a.price t.beam A l (v l) ≤ a.price t.beam A l (x l) + a.price t.beam A l (y l) := by
    have q := h.sound.supmod m t.beam hA l
    rw [f,g,i.1.split hb,ht.split j.2,ht.split hb] at q
    rw [add_comm]
    simpa [a.price_top,a.price_bot] using q
  subst K L
  let s := still U (M := M) (w := w) 1
  have eye := interior_subset (one_interior (ι := w.channel))
  let v₀ := (p.film s (c.plus d)).deg (p.q v) 1 - 1
  have low := (h.price s 1).eventually
    (le_mem_nhds (show v₀ < _ from sub_lt_self _ zero_lt_one))
  have rx := p.via_reg i.1 s one_interior ((p.quiet s j.2 eye).lower
    (low.mono (fun l hv => hv.trans (price s eye l))))
  have ry := p.via_reg j.2 s one_interior ((p.quiet s i.1 eye).lower
    (low.mono (fun l hv => hv.trans ((price s eye l).trans_eq (add_comm ..)))))
  refine ⟨rx,ry,fun t A hA => ?_⟩
  rw [← e]
  exact ((p.cap i.1 rx t hA).add (p.cap j.2 ry t hA)).ge (h.price t A)
    (Eventually.of_forall (price t hA))

lemma price_prod (hk : p.reg w c K) (hl : p.reg w d L) :
    p.reg w (c.plus d) (K.prod L) ∧ ∀ (t : Angle M U w) A,
      (p.film t (c.plus d)).deg (K.prod L) A = (p.film t c).deg K A + (p.film t d).deg L A := by
  classical
  obtain ⟨x,rfl,h⟩ := p.flash hk
  obtain ⟨y,rfl,f⟩ := p.flash hl
  have g (t : Angle M U w) A : Tendsto (fun i => a.price t.beam A i (a.tie x y i)) U.f
      (𝓝 ((p.film t c).deg (p.q x) A + (p.film t d).deg (p.q y) A)) := by
    simp only [h.sound.split f.sound]
    exact (h.price t A).add (f.price t A)
  let s := still U (M := M) (w := w) 1
  have v := p.via_value (h.sound.tie f.sound) s one_interior (g s 1)
  rw [p.q_tie] at v
  have r := v.2.antisymm ((p.price_factors v.1).2.2 s 1 (interior_subset one_interior))
  have z := p.via_flash (h.sound.tie f.sound) s one_interior
    (by rw [p.q_tie,← r]; exact g s 1)
  rw [← p.q_tie]
  exact ⟨z.reg,fun t A => tendsto_nhds_unique (z.price t A) (g t A)⟩

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
