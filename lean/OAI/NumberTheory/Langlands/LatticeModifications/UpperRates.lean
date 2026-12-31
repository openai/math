module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.WindowLower
import OAI.NumberTheory.Langlands.LatticeModifications.WindowOutput
import OAI.NumberTheory.Langlands.LatticeModifications.Width
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic

/-!
# Returning from windows to ordinary payment

Given a pressure upper bound (cover) on cofinal large-width schemes,
one obtains an upper bound on ordinary ranks. Indeed any competing ordinary
span of a bounded-cost list is detected, after reduction, somewhere
beneath such a window and so ranks compare.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter _root_.Topology
open scoped Ac

section Limit
variable [GenericSeed.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] {V : FB C}
  {ι : Type*}

lemma sup_genRed_le (s : Finset ι) (X : ι → Sb (gen C V)) (d : ℝ) :
    (s.sup fun i => genRed d (X i)) ≤ genRed d (s.sup X) :=
  Finset.sup_le fun _ hi => genRed_mono _ (Finset.le_sup hi)

lemma tendsto_sup_genRed (s : Finset ι) (X : ι → Sb (gen C V)) :
    Tendsto (fun d => rk (s.sup fun i => genRed d (X i)) / d) atTop
      (𝓝 (rk (s.sup X))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact (Sb.rk_bot _).symm
  | @insert i s _ ih =>
    have t := (PointJob.gap_limit (X i) (s.sup X)).add ih
    rw [gap_eq, sub_add_cancel, ← Finset.sup_insert] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
      rw [← add_div, Finset.sup_insert]
      refine div_le_div_of_nonneg_right ?_ hd.le
      apply add_le_of_le_sub_right
      rw [← gap_eq]
      exact gap_anti_right (sup_genRed_le s X d) _
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
      rw [div_le_iff₀ hd, mul_comm _ d, ← PointJob.weight _ hd.le]
      exact rk_mono (sup_genRed_le ..)

end Limit

namespace Capsule

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {c : Capsule C sites}
  {U : UFrame I} {r : ℝ}
  {t : ℕ → ∀ i, sites i → Prop}

lemma WindowLower.lower {t'}
    (h : c.WindowLower U t r) (le : t ≤ t') :
    Ordinary.Lower U c.mass c.unit r (c.inbox t') := by
  intro ε hε
  obtain ⟨n,b,g⟩ := h ε hε
  refine ⟨n,max 1 b, by positivity, ?_⟩
  filter_upwards [g] with i hi
  obtain ⟨N,x,a,p,v⟩ := hi
  refine ⟨N,fun j => c.cut i (x j), fun j => ⟨_,le _ _ _ (a j),rfl⟩,?_,?_⟩
  · exact p.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (c.unit_pos _).le)
  · specialize v 1 le_rfl
    rw [one_mul] at v
    conv_rhs =>
      rw [← one_mul (rk _), ← PointJob.weight _ zero_le_one]
    exact v.trans (rk_mono (sup_genRed_le ..))

lemma upper_of_cofinal [Serre.Available.{0}]
    (hv : c.Valid U)
    (h : ∀ g : I → ℝ, ∃ v : Viewport U,
      (∀ᶠ i in U.f, g i ≤ v.width i) ∧
      ∃ z, (c.dialTone hv v).Covers z (⋃ n, U.sees {x | t n x.1 x.2}) (fun _ => 1) ∧ rk z ≤ r) :
    Ordinary.Upper U c.mass c.unit r (c.inbox t) := by
  classical
  intro n B _ ε he
  by_contra bad
  have a : ∀ᶠ i in U.f, ∃ x : Finset (sites i),
      (∀ j ∈ x, t n i j) ∧ x.card * c.mass i ≤ B * c.unit i ∧
        (r + ε) * c.unit i < rk (x.sup (c.cut i)) := by
    rw [← Ultrafilter.eventually_not] at bad
    filter_upwards [bad] with i hi
    push Not at hi
    obtain ⟨N,R,incl,p,gt⟩ := hi
    choose X hx eq using incl
    refine ⟨Finset.univ.image X, ?_, ?_, gt.trans_le ?_⟩
    · intro y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact hx j
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (c.mass_pos i).le) p
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    · rw [Finset.sup_image]
      exact rk_mono (Finset.sup_congr rfl fun j _ => (eq j).symm).le
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp a
  choose! x xt xp xr using hs'
  have g0 (i : I) (hi : i ∈ s) :
      ∀ᶠ d : ℝ in atTop, (r + ε) * c.unit i < rk ((x i).sup fun y =>
        genRed d (c.cut i y)) / d :=
    (tendsto_sup_genRed ..).eventually (lt_mem_nhds (xr i hi))
  choose! g gd using fun i hi => eventually_atTop.1 (g0 i hi)
  obtain ⟨v,vw,z,zz,rz⟩ := h g
  let ts : ℕ → Set (Σ i, sites i) := fun n => {x | t n x.1 x.2}
  have hx : x ∈ rolls U c.mass c.unit ts :=
    ⟨n,B,mem_of_superset hs fun i hi => ⟨xt i hi,xp i hi⟩⟩
  have sh : Shadows U ts (fun _ => 1) (fun _ => 1) := Shadows.const 1
  have ge : r + ε ≤ rk z := by
    refine le_trans ?_ (rk_mono (sh.take_le hx zz))
    apply ge_of_tendsto (tendsto_roll hv v sh.top hx)
    filter_upwards [hs,vw,v.wide 1] with i hi dw ww
    unfold cost item
    rw [rk_sup_genTail_eq _ _ ww, mul_one, ← div_div, le_div_iff₀ (c.unit_pos _)]
    exact (gd i hi _ dw).le
  exact (lt_add_of_pos_right _ he).not_ge (ge.trans rz)

end Capsule
end OAI.NumberTheory.Langlands.LatticeModifications
