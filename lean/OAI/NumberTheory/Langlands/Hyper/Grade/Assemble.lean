module

public import OAI.NumberTheory.Langlands.Hyper.Grade.Projection
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Assembling maps from homogeneous pieces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

namespace Grade

variable {k : Type} [Field k] [CharZero k] {V W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (g : Grade k V)

open Filter

/-- Apply linear maps defined separately on each piece. -/
lemma exists_assemble (f : ∀ i, g.piece i →ₗ[k] W) :
    ∃ F : V →ₗ[k] W, ∀ i (x : g.piece i), F x = f i x := by
  let p (i) := (g.proj i).codRestrict (g.piece i) (g.homog_proj i)
  let approx (s : Finset ℤ) := ∑ i ∈ s, f i ∘ₗ p i
  have eh (i) (x : g.piece i) : ∀ᶠ s in Filter.atTop, approx s x = f i x := by
    filter_upwards [Filter.eventually_ge_atTop ({i} : Finset ℤ)] with s hs
    have hx : g.Homog i x := x.property
    rw [show approx s = _ from rfl, LinearMap.sum_apply, Finset.sum_eq_single_of_mem _ (hs
      (Finset.mem_singleton_self i))]
    · exact congrArg (f i) (Subtype.ext hx.proj_self)
    · intro j _ h
      have : p j x = 0 := Subtype.ext ((hx.proj_eq j).trans (ite_eq_right h))
      rw [LinearMap.comp_apply, this, map_zero]

  have stable (x : V) : ∃ y, ∀ᶠ s in atTop, approx s x = y := by
    induction x using g.induction with
    | homog _ _ hx => exact ⟨_,eh _ ⟨_,hx⟩⟩
    | add _ _ hx hy =>
      obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      refine ⟨x+y, ?_⟩
      filter_upwards [hx,hy] with s hx hy
      rw [map_add,hx,hy]
  choose F hF using stable
  refine ⟨⟨⟨F,?_⟩,?_⟩,?_⟩
  · intro x y
    obtain ⟨_,h,hx,hy⟩ := ((hF (x+y)).and ((hF x).and (hF y))).exists
    rw [← h,map_add,hx,hy]
  · intro r x
    change F _ = r • F x
    obtain ⟨_,h,hx⟩ := ((hF (r • x)).and (hF x)).exists
    rw [← h,map_smul,hx]
  · intro i x
    obtain ⟨_,h,hx⟩ := ((hF x.val).and (eh i x)).exists
    exact h.symm.trans hx

def assemble (f : ∀ i, g.piece i →ₗ[k] W) : V →ₗ[k] W := (g.exists_assemble f).choose

lemma Homog.assemble {g : Grade k V} {i : ℤ} {x : V} (hx : g.Homog i x) (f) :
    g.assemble (W := W) f x = f i ⟨x,hx⟩ :=
  (g.exists_assemble f).choose_spec i ⟨x,hx⟩

/-- Cutoff at i (retain degrees ≤ i). -/
def cutoff (i : ℤ) : V →ₗ[k] V :=
  g.assemble fun j => if j ≤ i then (g.piece j).subtype else 0

variable {g} {j : ℤ} {x : V}

lemma Homog.cutoff_eq (hx : g.Homog j x) (i : ℤ) :
    g.cutoff i x = if j ≤ i then x else 0 := by
  rw [cutoff,hx.assemble]
  split <;> rfl

lemma Degree.cutoff {h : Grade k W} {m : ℤ} {f : V →ₗ[k] W} (hf : g.Degree h m f)
    (i l : ℤ) (e : i+m = l) (x) : h.cutoff l (f x) = f (g.cutoff i x) := by
  induction x using g.induction with
  | homog _ _ hx =>
    rw [(hf.homog hx).cutoff_eq,hx.cutoff_eq,← e]
    simp only [add_le_add_iff_right]
    split <;> simp
  | add _ _ hx hy => simp only [map_add,hx,hy]

variable (g)

lemma cutoff_cutoff {i j : ℤ} (h : j ≤ i) (x) :
    g.cutoff i (g.cutoff j x) = g.cutoff j x := by
  induction x using g.induction with
  | homog n x hx =>
    rw [hx.cutoff_eq j]
    split
    · next hj => rw [hx.cutoff_eq i, ite_eq_left (hj.trans h)]
    · rw [map_zero]
  | add _ _ hx hy => rw [map_add, map_add,hx,hy]

omit [CharZero k] in
lemma degree_scale (t : kˣ) : g.Degree g 0 (g.scale t) :=
  degree_zero_iff.mpr fun _ _ => by rw [← scale_mul,← scale_mul,mul_comm]

end Grade
end OAI.NumberTheory.Langlands.Hyper
