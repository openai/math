module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Focus
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-!
# Partitioning a lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky} {X Y : Shape K}

namespace Shot

section
variable (d : Shot) {ι : Type*} [Fintype ι] {U V : ι → Shape K}

theorem panes_left (p : X.Partition U) (Y : Shape K) :
    d.Panes X Y U (fun _ => Y) where
  left := p.mask
  right _ := .refl _
  apart _ _ h := Or.inl (p.apart h)
  sum := by
    unfold area
    rw [d.contact_congr p.thick_sum .rfl]
    exact d.contact_sum_left ..

theorem panes_right (X : Shape K) (q : Y.Partition V) :
    d.Panes X Y (fun _ => X) V where
  left _ := .refl _
  right := q.mask
  apart _ _ h := Or.inr (q.apart h)
  sum := by
    unfold area
    rw [d.contact_congr .rfl q.thick_sum]
    exact d.contact_sum_right ..

theorem panes_prod {κ : Type*} [Fintype κ] {V : κ → Shape K}
    (p : X.Partition U) (q : Y.Partition V) :
    d.Panes X Y (fun i : ι × κ => U i.1) (fun i => V i.2) where
  left i := p.mask _
  right i := q.mask _
  apart := by
    intro i j h
    by_cases hi : i.1 = j.1
    · exact Or.inr (q.apart (fun hj => h (Prod.ext hi hj)))
    · exact Or.inl (p.apart hi)
  sum := by
    rw [Fintype.sum_prod_type, (d.panes_left p Y).sum]
    exact Finset.sum_congr rfl fun i _ => (d.panes_right (U i) q).sum

end

namespace Panes
variable {d : Shot} {ι : Type*} [Fintype ι] {U V : ι → Shape K} (p : d.Panes X Y U V)
include p

theorem onPane (h : d.On X Y) (i : ι) : d.On (U i) (V i) :=
  h.mask (p.left i) (p.right i)

theorem area_le (i : ι) : d.area (U i) (V i) ≤ d.area X Y := by
  rw [p.sum]
  exact Finset.single_le_sum (f := fun j => d.area (U j) (V j)) (fun _ _ => d.area_nonneg ..)
    (Finset.mem_univ i)

theorem area_mul_ratio (i : ι) : d.area X Y * (d.area (U i) (V i) / d.area X Y) =
    d.area (U i) (V i) := by
  rcases (d.area_nonneg X Y).eq_or_lt with e | h
  · rw [← e, zero_mul]
    exact le_antisymm (d.area_nonneg ..) ((p.area_le i).trans e.ge)
  · exact mul_div_cancel₀ _ h.ne'

theorem sum_ratio (h : 0 < d.area X Y) : ∑ i, (d.area (U i) (V i) / d.area X Y) = 1 := by
  rw [← Finset.sum_div, ← p.sum, div_self h.ne']

end Panes
end Shot

namespace Surface

variable {S : Static} {F : Surface K S} {d : Shot} {A : Alphabet}

namespace HasFocus
variable {U V : Shape K} (f : F.HasFocus)
  (h : d.On X Y) (m : U.Mask X) (n : V.Mask Y)

theorem focus_cut_left (x : (F.slot X).Cut A) :
    (f.focus h m n).cut ((F.left d X Y).cut x) = (F.left d U V).cut ((F.res m).cut x) := by
  rw [← Beam.cut_comp, (f.isFocus h m n).left, Beam.cut_comp]

theorem focus_flag_left (x : (F.slot X).Flag A) :
    (f.focus h m n).flag ((F.left d X Y).flag x) = (F.left d U V).flag ((F.res m).flag x) := by
  rw [← Beam.flag_comp, (f.isFocus h m n).left, Beam.flag_comp]

theorem focus_cut_right (x : (F.slot Y).Cut A) :
    (f.focus h m n).cut ((F.right d X Y).cut x) = (F.right d U V).cut ((F.res n).cut x) := by
  rw [← Beam.cut_comp, (f.isFocus h m n).right, Beam.cut_comp]

theorem focus_flag_right (x : (F.slot Y).Flag A) :
    (f.focus h m n).flag ((F.right d X Y).flag x) = (F.right d U V).flag ((F.res n).flag x) := by
  rw [← Beam.flag_comp, (f.isFocus h m n).right, Beam.flag_comp]

end HasFocus

theorem FocusLaw.hit_eq (f : F.FocusLaw) {ι : Type} [Fintype ι]
    {U V : ι → Shape K} (h : d.On X Y) (p : d.Panes X Y U V)
    (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    F.hit d x y = ∑ i, F.hit d ((F.res (p.left i)).cut x) ((F.res (p.right i)).cut y) := by
  have s := f.focus_split h p
  unfold hit
  rw [s.rk_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, p.area_mul_ratio, (s.exact i).inf, f.focus_cut_left, f.focus_cut_right]

end Surface

end OAI.NumberTheory.Langlands.GaloisReciprocity
