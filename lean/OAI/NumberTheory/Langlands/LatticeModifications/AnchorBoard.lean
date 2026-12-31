module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.Tube

/-!
# Stacks of test images

For a finite stack of generic test cuts, take total image length
in width w (length of sum of reductions). The width-delay estimate
compares the increment of this length to average length in larger
width, by convexity of length under lowering.

Over regimes with rates, the increment converges to the
clip of the piled-up tubes.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac
open Filter Topology

namespace Anchor

open CategoryTheory.Langlands

section

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [Measured C]
    [TauDepth C] [LengthComplete C] {V : FB C}
    {α : Type*} (s : Finset α) (u : α → Sb (gen C V))

def stack (w : ℝ) := rk (s.sup fun i => genRed w (u i))

lemma stack_nonneg (w : ℝ) : 0 ≤ stack s u w :=
  (len C).sb_nonneg _

lemma stack_bound {w : ℝ} (hw : 0 ≤ w) :
    stack s u w ≤ w * rk (s.sup u) := by
  suffices h : stack s u w ≤ rk (genRed w (s.sup u)) by simpa [rk_genRed, hw] using h
  exact rk_mono (Finset.sup_le (fun i hi => genRed_mono w (Finset.le_sup (f := u) hi)))

omit [GenericKit] [Measured C] [TauDepth C] [LengthComplete C] in
lemma push_finset_sup {X Y : C} (g : Mor X Y) (r : α → Sb X) :
    g.push (s.sup r) = s.sup (fun i => g.push (r i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, Mor.push_sup, ih]

lemma stack_tail {w d : ℝ} (h : w ≤ d) :
    rk (s.sup fun i => genTail d w (u i)) = stack s u w := by
  simp_rw [genTail_of_le h]
  rw [← push_finset_sup]
  exact (len C).sb_push_monic (monic_up V h) _

lemma stack_delay {h w W : ℝ} (hh : 0 < h) (lt : w < W) (pos : 0 < W) :
    (1 - w/W) * ((stack s u w - stack s u (w-h))/h) ≤ stack s u W / W := by
  let : Lowers (Sb (win W V)) :=
    { lower t := (tau t _).push
      lower_le _ _ := push_tau_le ..
      lower_nonpos e _ := by rw [tau_nonpos e, Mor.aid_push]
      lower_sup _ _ _ := Mor.push_sup ..
      lower_add {d t} hd ht _ := by rw [add_comm, tau_add ht hd, Mor.seq_push]
      gap_lower_le _ _ _ := Mor.gap_push .. }
  let k d := s.sup fun i => genTail W d (u i)
  have lowerK (d t) (hd : d ≤ W) (ht : 0 ≤ t) :
      lower t (k d) = k (d-t) :=
    lower_many _ _ _ _ (fun _ => lower_genTail hd ht _)
  have drop := lowerK W (W-w) le_rfl (sub_pos.mpr lt).le
  rw [sub_sub_cancel] at drop
  have fee := delay hh lt pos drop
  have r d (hd : d ≤ W) : gap (k d) ⊥ = stack s u d := by
    rw [gap, inf_bot_eq, Sb.rk_bot, sub_zero]
    exact stack_tail s u hd
  rw [clip,lowerK w h lt.le hh.le,r w lt.le,
    r _ ((sub_lt_self _ hh).le.trans lt.le), r W le_rfl] at fee
  exact fee

lemma stack_mono : Monotone (stack s u) := by
  intro x y h
  rw [← stack_tail s u h]
  exact rk_mono (Finset.sup_mono_fun fun _ _ => push_tau_le ..)

end

end Anchor

variable {I : Type} {U : UFrame I}
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]

omit [GenericKit] [∀ i, LengthComplete (C i)] in
lemma Sound.Shows.finite_sup {S : Sound U} {X : ∀ i, C i}
    {α : Type*} {a : α → S.Pic X} {x : α → ∀ i, Sb (X i)}
    (h : ∀ i, S.Shows (x i) (a i)) (s : Finset α) :
    S.Shows (fun i => s.sup fun j => x j i) (s.sup a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact S.shows_bot
  | @insert j _ _ ih =>
    simp only [Finset.sup_insert]
    exact (h j).sup ih

namespace Capsule
open Anchor

variable {sites : I → Type} (c : Capsule C sites)
  {α : Type*} (s : Finset α)
  {v : Viewport U}
  {u : α → ∀ i, Sb (gen _ (c.bundle i))}
  (hv : ∀ i, v.width i = 1)
  (hu : ∀ j, ∃ r, (c.sound v).Rate (u j) r)
include hu hv

lemma tendsto_stack (w : ℝ) :
    Tendsto (fun i => stack s (fun j => u j i) w / c.unit i)
      U.f (𝓝 (rk (s.sup fun j => (c.sound v).tube v.W (u j) w))) := by
  apply (Sound.Shows.finite_sup (fun j =>
    (hu j).choose_spec.shows v.W w) s).tendsto.congr'
  filter_upwards [v.wide w] with i hi
  dsimp [Sound.tubeRaw,Sound.scale,sound]
  rw [hv,one_mul,one_mul]
  rw [hv,one_mul] at hi
  rw [stack_tail s (fun j => u j i) hi]

lemma tendsto_increment (w : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun i => stack s (fun j => u j i) w / c.unit i -
        stack s (fun j => u j i) (w-h) / c.unit i)
      U.f (𝓝 (clip (s.sup fun j => (c.sound v).tube v.W (u j) w) ⊥ h)) := by
  rw [clip, lower_many _ _ _ _ (fun j =>
    (hu j).choose_spec.lower_tube (v.wide w) hh)]
  simp only [gap,inf_bot_eq, sub_sub_sub_cancel_right]
  exact (c.tendsto_stack s hv hu w).sub (c.tendsto_stack s hv hu _)

end Capsule
end OAI.NumberTheory.Langlands.LatticeModifications
