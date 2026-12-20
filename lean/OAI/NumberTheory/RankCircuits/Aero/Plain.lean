module

public import OAI.NumberTheory.RankCircuits.Aero.Asset

/-! # Market of a QPrice -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Blunt
variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (p : QPrice S v na k)

/-- Dummy extension of worth. -/
def value (D : Device S K) : EReal :=
  if _ : Finite D.X then embedBot (p.val D.loc D.val) + ((⨅ x, D.w x) : ℝ)
  else ⊥

lemma finite (D : Device S K) [Finite D.X] :
    value p D = embedBot (p.val D.loc D.val) + ((⨅ x, D.w x) : ℝ) := dite_eq_left (by infer_instance)

lemma infinite (D : Device S K) [Infinite D.X] :
    value p D = ⊥ := dite_eq_right (fun h => @not_finite D.X _ h)


lemma priced (D : Device S K) [Finite D.X] (c : ℝ)
    (h : Nonempty D.X → ∃ x, D.w x = c ∧ ∀ y, c ≤ D.w y) :
    value p D = embedBot (p.val D.loc D.val) + c := by
  rw [finite]
  rcases isEmpty_or_nonempty D.X with hh | hh
  · rw [show D.val = 0 from Subsingleton.elim .., p.val_zero]; simp
  obtain ⟨x,rfl,hx⟩ := h hh
  rw [show (⨅ y, D.w y) = D.w x from
    le_antisymm (ciInf_le (Set.finite_range _).bddBelow x) (le_ciInf hx)]

lemma empty (D : Device S K) [IsEmpty D.X] : value p D = ⊥ := by
  rw [finite, show D.val = 0 from Subsingleton.elim .., p.val_zero]
  simp

lemma value_prod (D E : Device S K) : value p (D.prod E) = value p D + value p E := by
  cases isEmpty_or_nonempty D.X
  · rw [empty,empty]; simp
  cases isEmpty_or_nonempty E.X
  · rw [empty, empty _ E]; simp
  rcases finite_or_infinite D.X with _ | _
  swap; · rw [infinite,infinite]; simp
  rcases finite_or_infinite E.X with _ | _
  swap; · rw [infinite,infinite _ E]; simp
  obtain ⟨x,hx⟩ := Finite.exists_min D.w
  obtain ⟨y,hy⟩ := Finite.exists_min E.w
  rw [priced p D _ (fun _ => ⟨_,rfl,hx⟩), priced p E _ (fun _ => ⟨_,rfl,hy⟩),
    priced p _ (D.w x + E.w y)]

  · change embedBot (p.val _ (tmul D.val E.val)) + _ = _
    rw [p.val_tmul,map_add,EReal.coe_add,add_add_add_comm]
  · exact fun _ => ⟨(x,y),rfl, fun _ => add_le_add (hx _) (hy _)⟩

lemma value_bonus (D : Device S K) (c) : value p (D.bonus c) = value p D + c := by
  cases isEmpty_or_nonempty D.X
  · rw [empty,empty]; simp
  rcases finite_or_infinite D.X with _ | _
  swap; · rw [infinite,infinite]; simp
  obtain ⟨x,hx⟩ := Finite.exists_min D.w
  rw [priced p D _ (fun _ => ⟨_,rfl,hx⟩), priced p _ (D.w x+c), EReal.coe_add, ← add_assoc]
  · exact fun _ => ⟨x,rfl, fun _ => add_le_add (hx _) le_rfl⟩


lemma value_read {A : Type} [AddCommMonoid A] [Module K A]
    (R : Reader S K A) [Finite R.X] {X} [Finite X] (L : Layout S X) (f : X → A) :
    value p (read R (baseDev L f)) =
      embedBot (p.val (R.loc.prod L) (fun y => R.val y.1 (f y.2))) +
      ((⨅ x, R.w x) : ℝ) := by
  apply priced
  rintro ⟨r,x⟩
  have : Nonempty R.X := ⟨r⟩
  obtain ⟨i,hi⟩ := Finite.exists_min R.w
  have b := (Set.finite_range R.w).bddBelow
  exact ⟨(i,x), by simp; exact le_antisymm (le_ciInf hi) (ciInf_le b _), by simp; exact fun _ _ => ciInf_le b _⟩

end Blunt
open Blunt

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

/-- Plain market attached to a QPrice. -/
def plain (p : QPrice S v na k) : Market S K where
  v := v
  na := na
  k := k
  q := p
  worth := value p
  prod := value_prod p
  bonus := value_bonus p
  iso {D E} e h hv hw := by
    rcases finite_or_infinite D.X with _ | _
    · have := Finite.of_equiv _ e
      rw [Blunt.finite,Blunt.finite,p.val_equiv e h hv]
      simp_rw [hw,e.iInf_comp]
    · have := Infinite.of_injective e e.injective
      rw [infinite,infinite]
  base L f := by
    rw [priced p _ 0 (fun ⟨x⟩ => ⟨x,rfl,fun _ => le_rfl⟩), EReal.coe_zero,add_zero]
  kernel := by
    intro A X Y _ _ _ _ L M f g G hp hc hg R
    cases isEmpty_or_nonempty Y
    · rw [empty]; exact bot_le
    rcases finite_or_infinite R.X with _ | _
    swap; · rw [infinite]; exact bot_le
    let := Fintype.ofFinite R.X
    rw [value_read,value_read]
    refine add_le_add (embedBot_le.mpr (p.mono_kernel (Layout.Pure.mul
      (Layout.pure_eq (M := R.loc) (f := fun a => a.1.1) (g := fun a => a.2.1)
        (by exact fun _ _ _ h => h.1.1) (by exact fun _ _ _ h => h.2.1))
      (hp.pull (f := fun a => (a.1.2,a.2.2)) (by exact fun _ _ _ h => ⟨h.1.2,h.2.2⟩))) ?_ ?_)) le_rfl

    · intro x
      specialize hc x.2
      simp only [ColumnBound,Fintype.sum_prod_type_right] at *
      split at * <;> simp [*,apply_ite v]
      intro a b; split; exact hc _; exact zero_le_one
    · simp [Fintype.sum_prod_type_right,hg,mul_comm]
