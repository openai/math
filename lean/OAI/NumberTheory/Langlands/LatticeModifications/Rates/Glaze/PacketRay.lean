module

public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Digit.Physical
public import OAI.NumberTheory.Langlands.Digit.Geometry.Ray
import OAI.NumberTheory.Langlands.Digit.DirectPi

/-!
# Assembling digit rays

Packets of digit rays, including postcomposition by a digit isomorphism
(that can mix all rows).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze

open Digit

section
variable {I : Type} [Fintype I]
  {X : I → Type} [∀ i, Lattice (X i)] {Y : Type} [Lattice Y]
  (g : ∀ i, Geometry (X i)) (G : Geometry Y)

/-- Data needed of a packet operation, to preserve rays. -/
structure Assembles (F : (∀ i, X i) → Y) : Prop where
  valid {x} (hx : ∀ i, (g i).valid (x i)) : G.valid (F x)
  gap {x y} (hx : ∀ i, (g i).valid (x i)) (hy : ∀ i, (g i).valid (y i)) :
    G.gap (F x) (F y) = ∑ i, (g i).gap (x i) (y i)
  std : F (fun i => (g i).std) = G.std
  shift (t : ℝ) (x) : F (fun i => (g i).delta t (x i)) = G.delta t (F x)
  join (x y) : F (fun i => x i ⊔ y i) = F x ⊔ F y

namespace Assembles
variable {g G} {F : (∀ i, X i) → Y} (h : Assembles g G F)

include h

lemma rank {x y} (hx : ∀ i, (g i).valid (x i)) (hy : ∀ i, (g i).valid (y i)) :
    G.rank (F x) (F y) = ∑ i, (g i).rank (x i) (y i) := by
  unfold Geometry.rank
  rw [h.gap hx hy, h.gap hy hx, Finset.sum_add_distrib]

variable [∀ i, (g i).Laws]

lemma cost {x} (hx : ∀ i, (g i).valid (x i)) :
    G.cost (F x) = ∑ i, (g i).cost (x i) := by
  unfold Geometry.cost
  rw [← h.std, h.gap (fun i => (g i).valid_std) hx,
    h.gap hx (fun i => (g i).valid_std), Finset.sum_sub_distrib]

lemma window {a b x} (hx : ∀ i, (g i).Window a b (x i)) :
    G.Window a b (F x) := by
  have hv i := (hx i).valid
  have hs t i := (g i).valid_delta t (g i).valid_std
  refine ⟨h.valid hv, ?_, ?_⟩
  · rw [← h.std, ← h.shift, h.gap hv (hs a)]
    exact Finset.sum_eq_zero fun i _ => (hx i).lo
  · rw [← h.std, ← h.shift, h.gap (hs b) hv]
    exact Finset.sum_eq_zero fun i _ => (hx i).hi

lemma ray {x : ∀ i, ℝ → X i} {r : I → ℝ} {T}
    (hx : ∀ i, (g i).Ray T (r i) (x i)) :
    G.Ray T (∑ i, r i) (fun t => F (fun i => x i t)) := by
  have hv {t} (ht : t ∈ Set.Icc 0 T) i := ((hx i).window ht).valid
  constructor
  · exact fun ht => h.window (fun i => (hx i).window ht)
  · intro t ht
    rw [h.cost (hv ht), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hx i).cost ht
  · intro s t hs hst ht
    have hc i := (g i).valid_sup (hv ⟨hs.trans hst,ht⟩ i)
      ((g i).valid_delta s (g i).valid_std)
    rw [← h.std, ← h.shift, ← h.join, h.rank (hv ⟨hs,hst.trans ht⟩) hc]
    exact Finset.sum_eq_zero fun i _ => (hx i).rank_clip hs hst ht

end Assembles
end

variable (p : ℕ) [Fact p.Prime] [ShellAPI]
  {I : Type} [Fintype I] [DecidableEq I]
  (D : I → Type) [∀ i, AddCommGroup (D i)] [∀ i, Finite (D i)] [∀ i, PPower p (D i)]

lemma combine : Assembles (fun i => physical p (D i)) (physical p _) directPi where
  valid h := IsShellOn.directPi h
  gap hx hy := gapOn_directPi hx hy
  std := directPi_std
  shift t _ := directPi_delta t
  join x y := by
    funext u
    rw [Pi.sup_apply, directPi_apply, directPi_apply, directPi_apply, ← dPi_sup]
    rfl

lemma mix (f : (∀ i, D i) ≃+ (∀ i, D i)) :
    Assembles (fun i => physical p (D i)) (physical p _)
      (fun x => project f.toAddMonoidHom (directPi x)) where
  valid hx := IsShellOn.project ((combine p D).valid hx) f.surjective
  gap hx hy :=
    (gapOn_equiv f ((combine p D).valid hx) ((combine p D).valid hy)).trans
      ((combine p D).gap hx hy)
  std := by
    rw [(combine p D).std]
    exact funext fun _ => DA.map_std p f.surjective
  shift t x := by
    rw [(combine p D).shift]
    exact project_delta _ _ _
  join x y := by
    rw [(combine p D).join]
    funext u
    exact Submodule.map_sup _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Glaze
