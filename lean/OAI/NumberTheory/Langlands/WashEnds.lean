module
public import OAI.NumberTheory.Langlands.LocalRecipe.Wash
public import OAI.NumberTheory.Langlands.GenericBasic

import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.CategoryTheory.Langlands.GenRedCell

/-!
# Strict images under endpoint wash

Completes 'calculus:zoom': at endpoints the image of an integral arrow
is strict and its generic rank is the limit of normalized image lengths.
In our formulation completion of the formal-bundle category under the
needed limits is automatic for the zoomed model (whether or not we started
complete).

One can pass from linearity of image length to flatness and compatible
images as in the paper. Here we deduce the exact image factorization
instead through the independently proved generic theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open Filter
open scoped Ac Topology
universe u v

section
variable {C : Ac.{u}} [Abel C] [TauDepth C] {A B : FB C}

/-- Strict image: epi-mono factorization on all windows.
By `Mor.StrictEpi.short` etc. (`Sat`) also gives strict kernel,
cokernel, and exact sequences. -/
def Mor.StrictImage (f : Mor A B) : Prop :=
  ∃ (X : FB C) (p : Mor A X) (i : Mor X B), p.StrictEpi ∧ i.StrictMono ∧ p ≫ₐ i = f

variable [GenericSeed.{u}] [Measured C] [LengthComplete C]

theorem strictImage_of_rank_eq (f : Mor A B) (r : ℝ)
    (h : ∀ d : ℝ, 0 < d → (len C).rk ((win d).map f) / d = r) :
    f.StrictImage ∧ (len (FG C)).rk ((gen C).map f) = r := by
  have g : (len (FG C)).rk ((gen C).map f) = r := by
    refine tendsto_nhds_unique (tendsto_gen_rank f) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd using (h d hd).symm
  refine ⟨?_, g⟩
  obtain ⟨X,_,i,_,s,k⟩ := gen_lift_cut ((gen C).map f).range
  obtain ⟨p,hp⟩ := (s.mono.gen_range_factor f).mp (by rw [k])
  refine ⟨X,p,i,fun d => (len_faithful C).epic_of_rk ?_,s.mono,hp⟩
  rcases le_or_gt d 0 with hd|hd
  · rw [Length.win_eq,max_eq_right hd,zero_mul,Length.rk_win_nonpos _ _ hd]
  have e : len (FG C) (gen C X) = r := by
    rw [← g, Length.rk, ← k]
    exact ((len _).rk_monic s.gen.monic).symm
  rw [← (len C).rk_seq_monic _ (s.mono d), ← AF.map_seq,hp,Length.win_eq, ← len_gen,e,
    max_eq_left hd.le,mul_comm]
  exact (div_eq_iff hd.ne').mp (h d hd)

end

namespace LocalRecipe

open CategoryTheory.Langlands

variable {I : Type u} {U : UFrame I} {C : Ac.{v}}
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] {R : LocalRecipe U (fun _ => C)}
  [Serre.Available.{max u v}] [GenericSeed.{max u v}]
  [LengthComplete R.cat] {A B : FB C}

theorem Washes.residue_strictImage (h : R.Washes)
    (hc : Tendsto (fun i => R.depth i 1) U.f (𝓝 0)) (f : Mor A B) :
    (R.fixed.map f).StrictImage ∧
      (len (FG R.cat)).rk ((gen R.cat).map (R.fixed.map f)) = (len C).winZero f :=
  strictImage_of_rank_eq _ _ fun _ => h.residue_fixed hc f

theorem Washes.recession_strictImage (h : R.Washes)
    (hc : Tendsto (fun i => R.depth i 1) U.f atTop) (f : Mor A B) :
    (R.fixed.map f).StrictImage ∧
      (len (FG R.cat)).rk ((gen R.cat).map (R.fixed.map f)) = (len C).winTop f :=
  strictImage_of_rank_eq _ _ fun _ => h.recession_fixed hc f

theorem Washes.pp (h : R.Washes)
    (hc : Tendsto (fun i => R.depth i 1) U.f (𝓝 0) ∨ Tendsto (fun i => R.depth i 1) U.f atTop)
    {E : FB C} (f : Mor A B) (g : Mor A E) (d : ℝ) :
    ((win d).map (R.fixed.map g)).push ((win d).map (R.fixed.map f)).ker =
    genRed d (((gen _).map (R.fixed.map g)).push ((gen _).map (R.fixed.map f)).ker) := by
  have he {X Y : FB C} (k : Mor X Y) : winDeficit d (R.fixed.map k) = 0 := by
    rw [winDeficit]
    rcases le_or_gt d 0 with hd|hd
    · rw [max_eq_right hd,Length.rk_win_nonpos _ _ hd,zero_mul,sub_zero]
    rw [max_eq_left hd.le,sub_eq_zero,mul_comm,eq_comm, ← div_eq_iff hd.ne']
    rcases hc with ho|ho
    · rw [h.residue_fixed ho k hd,(h.residue_strictImage ho k).2]
    · rw [h.recession_fixed ho k hd,(h.recession_strictImage ho k).2]
  have t := genRed_pp d R.fixed f g
  rw [he,he,add_zero] at t
  exact rdist_eq_zero.mp (t.antisymm (rdist_nonneg ..))

end LocalRecipe
end OAI.NumberTheory.Langlands
