module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Beam

/-!
# Tents

Temperatures on rays. Signed temperature is polyhedral in angle and
inverse radius. Positive parts supported away from the vertex if
dominated by a beam; we include this domination in tent profiles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Filter Analysis.Langlands.Square

inductive Ramp : Image → Prop
  | sharp {u} (s) : Pilot u → Ramp (sharp u s)
  | sup {f g} : Ramp f → Ramp g → Ramp (f ⊔ g)

inductive Sails : Image → Prop
  | ramp {f} : Ramp f → Sails f
  | inf {f g} : Sails f → Sails g → Sails (f ⊓ g)

structure Tent (f : Image) : Prop where
  sails : Sails f
  nn : 0 ≤ f
  beam : ∃ g, Beam g ∧ f ≤ g ⊔ 0

variable {f g : Image} {d : ℝ}

lemma Beam.ramp (h : Beam f) : Ramp f := by
  induction h with
  | sharp hu => exact .sharp _ hu
  | sup _ _ ih ik => exact ih.sup ik

lemma Ramp.flat (d) : Ramp (flat d) := by
  simpa [W.sharp,rate_zero] using! sharp 0 (.const d)

lemma Ramp.rate (d) : Ramp (rate d) := by
  convert sharp (-d) (.const 0) using 1
  ext; simp [W.sharp,W.rate,neg_div]

lemma Ramp.beam (h : Ramp f) : ∀ᶠ d in atTop, Beam (f - W.rate d) := by
  induction h with
  | sharp s hu =>
    filter_upwards [eventually_gt_atTop (-s)] with d hd
    rw [sharp_sub]; exact .sharp hu (by linarith)
  | sup _ _ ih ik =>
    filter_upwards [ih,ik] with _ a b
    rw [sup_sub]; exact a.sup b

lemma Ramp.add (h : Ramp f) (k : Ramp g) : Ramp (f + g) := by
  induction h with
  | @sharp u s hu =>
    induction k with
    | sharp t hv =>
      convert sharp (s+t) (hu.add hv) using 1
      rw [W.sharp,W.sharp,W.sharp,rate_add,sub_add_sub_comm]; rfl
    | sup _ _ ih ik => rw [add_sup]; exact ih.sup ik
  | sup _ _ ih ik => rw [sup_add]; exact ih.sup ik

lemma Ramp.slide (h : Ramp f) (d) : Ramp (slide d f) := by
  induction h with
  | sharp _ hu => rw [slide_sharp]; exact .sharp _ hu
  | sup _ _ ih ik => exact ih.sup ik

namespace Sails

lemma sharp {u} (s) (hu : Pilot u) : Sails (sharp u s) := .ramp (.sharp s hu)
lemma flat (d) : Sails (flat d) := .ramp (.flat d)
lemma rate (d) : Sails (rate d) := .ramp (.rate d)
lemma zero : Sails 0 := .flat 0

lemma sup (h : Sails f) (k : Sails g) : Sails (f ⊔ g) := by
  induction h with
  | ramp h =>
    induction k with
    | ramp k => exact .ramp (h.sup k)
    | inf _ _ ih ik => rw [sup_inf_left]; exact ih.inf ik
  | inf _ _ ih ik => rw [sup_inf_right]; exact ih.inf ik

lemma add (h : Sails f) (k : Sails g) : Sails (f + g) := by
  induction h with
  | ramp h =>
    induction k with
    | ramp k => exact .ramp (h.add k)
    | inf _ _ ih ik => rw [add_inf]; exact ih.inf ik
  | inf _ _ ih ik => rw [inf_add]; exact ih.inf ik

lemma slide (h : Sails f) (d) : Sails (slide d f) := by
  induction h with
  | ramp h => exact .ramp (h.slide d)
  | inf _ _ ih ik => exact ih.inf ik

lemma continuous (h : Sails f) : Continuous f := by
  induction h with
  | ramp h =>
    induction h with
    | sharp _ hu =>
      exact (hu.tap.continuous.comp continuous_fst).sub (continuous_const.div
        continuous_radius (fun _ => (radius_pos _).ne'))
    | sup _ _ ih ik => exact ih.sup ik
  | inf _ _ ih ik => exact ih.inf ik
end Sails

lemma Beam.tent (h : Beam f) : Tent (f ⊔ 0) :=
  ⟨.sup (.ramp h.ramp) .zero,le_sup_right,_,h,le_rfl⟩

namespace Tent

lemma zero : Tent 0 := ⟨.zero,le_rfl,_,.sharp (.const 0) zero_lt_one,le_sup_right⟩

lemma of_le (h : Tent f) (k : Sails g) (hn : 0 ≤ g) (le : g ≤ f) : Tent g :=
  let ⟨_,b,m⟩ := h.beam
  ⟨k,hn,_,b,le.trans m⟩

lemma sup (h : Tent f) (k : Tent g) : Tent (f ⊔ g) := by
  obtain ⟨_,a,m⟩ := h.beam
  obtain ⟨_,b,n⟩ := k.beam
  exact ⟨h.sails.sup k.sails,le_sup_of_le_left h.nn,_,a.sup b,
    sup_le (m.trans (sup_le_sup le_sup_left le_rfl))
      (n.trans (sup_le_sup le_sup_right le_rfl))⟩

lemma cut (h : Tent f) (k : Sails g) (hn : 0 ≤ g) : Tent (f ⊓ g) :=
  h.of_le (h.sails.inf k) (le_inf h.nn hn) inf_le_left

lemma inf (h : Tent f) (k : Tent g) : Tent (f ⊓ g) := h.cut k.sails k.nn

lemma slide (h : Tent f) (d) : Tent (slide d f) :=
  let ⟨_,a,m⟩ := h.beam
  ⟨h.sails.slide d,fun x => h.nn (back d x),_,a.slide d,fun x => m (back d x)⟩

lemma peel (h : Tent f) (hd : 0 ≤ d) : Tent (peel d f) := by
  refine h.of_le ?_ (peel_nonneg _ _)
    (fun x => max_le (sub_le_self _ hd) (h.nn x))
  rw [show MT.peel d f = (f + flat (-d)) ⊔ 0 from
    funext fun _ => congrArg (max · 0) (sub_eq_add_neg ..)]
  exact (h.sails.add (.flat _)).sup .zero

lemma fade (h : Tent f) (hd : 0 ≤ d) : Tent (fade d f) := by
  refine h.of_le ?_ (fade_nonneg _ _)
    (fun x => max_le (sub_le_self _ (rate_nonneg hd x)) (h.nn x))
  rw [show MT.fade d f = (f + rate (-d)) ⊔ 0 by ext; simp [MT.fade,rate,neg_div,sub_eq_add_neg]]
  exact (h.sails.add (.rate _)).sup .zero
end Tent

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

