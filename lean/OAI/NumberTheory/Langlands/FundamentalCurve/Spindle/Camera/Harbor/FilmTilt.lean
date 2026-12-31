module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.Film
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Ceiling
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.WireFee

/-!
# Common recovery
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
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

open scoped Matrix.Norms.Elementwise
variable {c : Col} {x : a.cord w c}
section
variable [DecidableEq w.channel] {s : Angle M U w}

lemma tilt_trace (h : p.lift s x) (t : Angle M U w) :
    Tendsto (fun i => (a.play t.beam c i).deg (x i) 1) U.f
      (𝓝 ((p.film s c).deg (p.q x) 1)) := by
  let f j := (p.film s c).deg (p.q x) (probe 0 (Pi.single j 1))
  have k (j) : Tendsto (fun i => M.eval (a.pot (x i)) (M.square (M.basis j))) U.f (𝓝 (f j)) := by
    have e : Tendsto (fun i => (s.scale i j.1)^2) U.f (𝓝 1) := by
      simpa using (s.follows.lim_scale j.1).pow 2
    have l := (Match.tends h (probe 0 (Pi.single j 1))).div e (by simp)
    rw [div_one] at l
    refine l.congr' ?_
    filter_upwards [e.eventually_ne one_ne_zero] with i hi
    simp only [Pi.div_apply,a.tip,mul_div_cancel_left₀ _ hi]
  have u (v : Angle M U w) :
      Tendsto (fun i => (a.play v.beam c i).deg (x i) 1) U.f (𝓝 (∑ j, f j)) := by
    simp only [a.eye_price,a.tip]
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa using ((v.follows.lim_scale j.1).pow 2).mul (k j)
  rw [show _ = ∑ j, f j from tendsto_nhds_unique (Match.tends h 1) (u s)]
  exact u t

lemma tilt_le {K} (hk : (p.film s c).reg K) (t : Angle M U w) :
    (p.film t c).reg K ∧ (p.film s c).deg K 1 ≤ (p.film t c).deg K 1 := by
  obtain ⟨x,rfl,h⟩ := (p.all s c).attain K hk
  have l := p.tilt_trace h t
  have k := Match.reg_lim (x := x) (p.all t c) one_interior h.regular l
  exact ⟨k,(Match.cap (x := x) (p.all t c) (interior_subset one_interior) h.regular k).bound l⟩

end

lemma tilt_reg {K} {s : Angle M U w} (hk : (p.film s c).reg K) (t : Angle M U w) :
    (p.film t c).reg K := by
  classical
  exact (p.tilt_le hk t).1

lemma tilt_lift {s : Angle M U w} (h : p.lift s x) (t : Angle M U w) : p.lift t x := by
  classical
  obtain ⟨k,l⟩ := p.tilt_le h.reg t
  apply Match.via (x := x) (p.all t c) one_interior h.regular
  rw [← l.antisymm (p.tilt_le k s).2]
  exact p.tilt_trace h t

/-- Regularity at the static unit phase. -/
abbrev reg (w : Tree) (c : Col) := (p.film (still U (w := w) 1) c).reg

lemma common (t : Angle M U w) (c : Col) : (p.film t c).reg = p.reg w c :=
  funext fun _ => propext ⟨fun h => p.tilt_reg h _,fun h => p.tilt_reg h _⟩

structure Flash (x : a.cord w c) : Prop where
  sound : a.Sound x
  lift (t : Angle M U w) : p.lift t x

lemma flash_of (b : a.Sound x) {t : Angle M U w} (h : p.lift t x) : p.Flash x :=
  ⟨b,p.tilt_lift h⟩

lemma flash {K} (hk : p.reg w c K) : ∃ x, p.q x = K ∧ p.Flash x := by
  classical
  obtain ⟨x,rfl,h⟩ := (p.all _ c).attain K hk
  let y : a.cord w c := fun i => if a.stake w c i (x i) then x i else ⊥
  have e : ∀ᶠ i in U.f, x i = y i := h.regular.mono fun i k => (ite_eq_left k).symm
  refine ⟨y,((p.lim w c).congr e).symm,p.flash_of ?_ (Match.congr h e)⟩
  intro i
  unfold y
  split
  · assumption
  · exact (a.good ..).bot

lemma cap (b : a.Sound x) (hk : p.reg w c (p.q x)) (t : Angle M U w) {A}
    (h : A ∈ tests w.channel) :
    Ceiling U.f (fun i => a.price t.beam A i (x i)) ((p.film t c).deg (p.q x) A) :=
  Match.cap (x := x) (p.all t c) h (Eventually.of_forall b) (p.tilt_reg hk t)

lemma via_reg (b : a.Sound x) (t : Angle M U w) {A}
    (h : A ∈ interior (tests w.channel))
    (lo : ∃ v, ∀ᶠ i in U.f, v ≤ a.price t.beam A i (x i)) :
    p.reg w c (p.q x) :=
  p.tilt_reg (Match.reg (x := x) (p.all t c) h (Eventually.of_forall b) lo) _

lemma via_flash (b : a.Sound x) (t : Angle M U w) {A}
    (h : A ∈ interior (tests w.channel))
    (lim : Tendsto (fun i => a.price t.beam A i (x i)) U.f (𝓝 ((p.film t c).deg (p.q x) A))) :
    p.Flash x :=
  p.flash_of b (Match.via (x := x) (p.all t c) h (Eventually.of_forall b) lim)

lemma via_value (b : a.Sound x) (t : Angle M U w) {A}
    (h : A ∈ interior (tests w.channel)) {v}
    (lim : Tendsto (fun i => a.price t.beam A i (x i)) U.f (𝓝 v)) :
    p.reg w c (p.q x) ∧ v ≤ (p.film t c).deg (p.q x) A :=
  have hk := p.tilt_reg (Match.reg_lim (x := x) (p.all t c) h (Eventually.of_forall b) lim)
    (still U 1)
  ⟨hk, (p.cap b hk t (interior_subset h)).bound lim⟩

variable {p}

lemma Flash.reg (h : p.Flash x) : p.reg w c (p.q x) :=
  (h.lift _).reg

lemma Flash.price (h : p.Flash x) (t : Angle M U w) (A) :
    Tendsto (fun i => a.price t.beam A i (x i)) U.f (𝓝 ((p.film t c).deg (p.q x) A)) :=
  Match.tends (h.lift t) A

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
