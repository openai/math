module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Mask
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FourPoles

/-!
# Mask lower bound at center

Change all tap windows separately at the center (bottom and top
zero), supplying a checksum tensor as in OAI.NumberTheory.Transcendence.PeriodRelations.Score.Paint.Pole.
Here in additive groups; Fourier calculation for the mask in
its primal basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation GHZ PhaseCost Tensor Tensor.Flat
open scoped Classical

namespace Bridge

-- Frequency format. k at hub, outer i and j, inner (r,s).
abbrev Format (X : Type) := (X × X) × (X × X) × X

def layout (X : Type) (p : Plane) (R : ℝ) : Layout Plane (Format X) :=
  (Pole.corner X (wall (-R)) (wall R)).prod
    ((Layout.atom (wall 0) _).prod (Layout.atom p _))

variable {X : Type} [AddCommGroup X]

def sign : Format X → ℂ
  | ((i,j),(r,s),k) => if r = i ∧ s = j ∧ r+s = k then 1 else 0

def dispatch (q : Format X) : Pole.Table X :=
  let w := q.2.1.1 + q.2.1.2
  (((q.1.1,w),(q.1.1,q.2.2)), ((q.1.2,w),(q.1.2,q.2.2)))

lemma route [Fintype X] (p : Plane) (R : ℝ) :
    (layout X p R).Res sign (Pole.input X p R)
      (Pole.Circle.table inferInstance) := by
  refine send dispatch ?_ ?_
  · rintro z q q' ⟨⟨i,j⟩,h,k⟩
    have m (e : z = wall 0) := congrArg (fun t : X × X => t.1 + t.2) (h e)
    exact ⟨⟨⟨i,m⟩,i,k⟩,⟨j,m⟩,j,k⟩
  · intro f
    rw [Pole.Circle.table, read_emit]
    simp [PhaseCost.read, Fintype.sum_prod_type, sign, ite_and]
    rfl

end Bridge

variable {X Y : Type} [Fintype X] [Fintype Y] {g : AddCommGroup X} {k : AddCommGroup Y}

namespace Chart

variable {n : ℕ} (c : Chart g k n)

lemma read_vec_mat (f) :
    PhaseCost.read (ThermalPrice.vec c.mat) f =
      ∑ y, ∑ i : Fin n → X, ∑ j : Fin n → X,
        f (y,(i,i+c.B y),(j,j+c.T y)) := by
  simp [PhaseCost.read, ThermalPrice.vec, mat, Fintype.sum_prod_type, ite_and]

def transfer (x : Y × Mask.Port X n) (s : Bridge.Format (AddChar Y ℂ)) : ℂ :=
  ((Fintype.card Y : ℂ)^3)⁻¹ *
    (s.2.2 (-x.1) *
      (s.2.1.1 (c.B.symm x.2.1.2) * s.2.1.2 (c.T.symm x.2.2.2) *
        (s.1.1 (-(c.B.symm x.2.1.1)) * s.1.2 (-(c.T.symm x.2.2.1)))))

lemma transfer_sum (i j r s u : AddChar Y ℂ) :
    PhaseCost.read (ThermalPrice.vec c.mat) (fun x => c.transfer x ((i,j),(r,s),u)) =
      Bridge.sign ((i,j),(r,s),u) := by
  have step (y a b) : c.transfer (y,(a, a+c.B y),(b,b+c.T y)) ((i,j),(r,s),u) =
      ((Fintype.card Y : ℂ)^3)⁻¹ *
        ((r+s-u) y * ((r-i) (c.B.symm a) * (s-j) (c.T.symm b))) := by
    simp only [transfer, map_add, AddEquiv.symm_apply_apply, AddChar.map_add_eq_mul,
      AddChar.sub_apply, AddChar.add_apply]
    ring
  rw [read_vec_mat]
  simp only [step, ← Finset.mul_sum, ← Finset.sum_mul]
  have sum (f : AddChar Y ℂ) (e : (Fin n → X) ≃+ Y) :
      ∑ a, f (e a) = ∑ y, f y := e.toEquiv.sum_comp _
  rw [sum (r-i) c.B.symm, sum (s-j) c.T.symm,
    AddChar.sum_eq_ite, AddChar.sum_eq_ite, AddChar.sum_eq_ite, Bridge.sign, ite_and, ite_and]
  simp only [sub_eq_zero]
  split_ifs <;> solve | simp | field_simp

lemma route (p : Plane) (R : ℝ) :
    ((Mask.portLayout X R (0 : Pos n)).scene p Y).Res (ThermalPrice.vec c.mat)
      (Bridge.layout (AddChar Y ℂ) p R) Bridge.sign := by
  refine (Layout.res_iff ..).mpr
    ⟨fun w => c.transfer w.1 w.2, ?_,
      fun ⟨⟨i,j⟩,⟨r,s⟩,u⟩ => (c.transfer_sum i j r s u).symm⟩
  unfold transfer
  refine Layout.Pure.mul (Layout.pure_const ..)
    (Layout.Pure.mul (Layout.At.pure (s := p) ?_)
      (Layout.Pure.mul (Layout.At.pure (s := wall 0) ?_)
        (Layout.Pure.mul (Layout.At.pure (s := wall (-R)) ?_) (Layout.At.pure (s := wall R) ?_))))
  · intro x y h
    dsimp only
    rw [h.1.1 rfl, h.2.2.2 rfl]
  · intro x y h
    have b : x.1.2.1.2 = y.1.2.1.2 := funext fun _ => (h.1.2 _ rfl).1.2 _ rfl
    have t : x.1.2.2.2 = y.1.2.2.2 := funext fun _ => (h.1.2 _ rfl).2.2 _ rfl
    dsimp only
    rw [b, t, h.2.2.1 rfl]
  · intro x y h
    dsimp only
    rw [(h.1.2 _ rfl).1.1 rfl, h.2.1.1 rfl]
  · intro x y h
    dsimp only
    rw [(h.1.2 _ rfl).2.1 rfl, h.2.1.2 rfl]

open Filter

lemma center {v : Profile} (hv : v.Tight) (hc : OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v) (s : Side) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ income v s (c.mask R 0) := by
  refine ge_of_tendsto (tendsto_net hv ..) ?_
  filter_upwards [eventually_ge_atTop 0] with h hh
  have m := (Pole.Circle.lower _ hv hc s hh hR).trans
    (charge_le _ ((c.route _ _).trans (Bridge.route _ _)) (Pole.Circle.table_ne _))
  have eq : PhaseCost.size (AddChar Y ℂ) = PhaseCost.size Y := by simp [PhaseCost.size, AddChar.card_eq]
  rw [eq] at m
  have size : PhaseCost.size Y = n * PhaseCost.size X := by
    unfold PhaseCost.size
    rw [Fintype.card_congr c.B.toEquiv, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  change 0 ≤ charge v ((Mask.portLayout X R 0).scene (s.hub h) Y) (ThermalPrice.vec c.mat) -
    h * PhaseCost.size Y + rent X R (0 : Pos n)
  simp [rent_eq]
  rw [size] at m ⊢
  linear_combination m

end Chart
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
