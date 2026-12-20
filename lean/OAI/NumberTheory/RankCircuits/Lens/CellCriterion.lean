/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.HMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

open RateGrid
open scoped Tally

variable {g G : Scale} {κC : HX.Sig G} {C : HX G κC} {s : Slot}

namespace RadialView
variable {X Y : C.Obj}

namespace On
variable {P : RadialView X} {Q : RadialView Y} {U V : X.Sub}
variable {f : CellMass G}

/-- **Cell criterion**, lower bound:
a right-endpoint claim on every interval improves to the horizontal length
if the source of the bound is superadditive on intervals. -/
theorem cell_lower (p : P.On s.a s.b) (hs : s.Warm g G) (m : g.Mod U.dim.val)
    (hf : f.Super s g)
    (lo : ∀ {x y}, s.Cell x y →
      y⁻¹ * ((P.slice x y).image U).dim.val ≤ₐ[g.v] (f x y).val)
    (lf : Legal f := by legal) :
    ∀ {x y}, s.Cell x y →
      (P.hl s ((P.slice x y).image U)).val ≤ₐ[g.v] (f x y).val := by
  refine (p.hlMass_upper hs m).compare hs hf ?_ lf
  intro x y c
  have := s.b_le
  have e : (P.dimMass U x y).val ≤ₐ[g.v] y * (f x y).val :=
    (scale_iff (by trop) (by trop) (by trop)).1.mp (lo c)
  trop [p.hlMass_ratio hs m c]

/-- **Cell criterion**, equality case: forces radial stability.
Use with `cell_lower`. -/
theorem cell_split (p : P.On s.a s.b) (hs : s.Warm g G)
    (hf : f.Super s g)
    (lo : ∀ {x y}, s.Cell x y →
      (P.hl s ((P.slice x y).image U)).val ≤ₐ[g.v] (f x y).val)
    (eq : (f s.a s.b).val ≤ₐ[g.v] (P.hl s U).val) :
    P.Split g U := by
  intro x
  rcases le_total x s.a with e | e
  · rw [p.of_le e]
    apply HX.LeAt.of_le
    rw [Hom.image_le]
    intro s z _
    simp
  rcases le_total s.b x with j | j
  · rw [p.of_ge j]
    apply HX.LeAt.of_le
    rw [Hom.image_le]
    intro s z hz
    simpa
  have c : s.Cell s.a x := ⟨le_rfl,e,j⟩
  have d : s.Cell x s.b := ⟨e,j,le_rfl⟩
  apply (p.hl_cut_iff hs (p.proj _) (fun _ => p.comm _ _) U).mpr
  have e₂ : P.slice x s.b = Hom.id X - P x := by rw [slice,p.right]
  rw [← e₂, ← p.slice_left x]
  have e₃ := p.hl_slice_le_add U e j
  rw [p.slice_image_all] at e₃
  rtrop [lo c,lo d,hf c d]

theorem cell_eq (p : P.On s.a s.b)
    (hf : f.Super s g)
    (lo : ∀ {x y}, s.Cell x y →
      (P.hl s ((P.slice x y).image U)).val ≤ₐ[g.v] (f x y).val)
    (eq : (f s.a s.b).val ≤ₐ[g.v] (P.hl s U).val) :
    ∀ {x y}, s.Cell x y →
      (P.hl s ((P.slice x y).image U)).val =ₐ[g.v] (f x y).val := by
  intro x y c
  have d : s.Cell s.a x := by trop
  have e : s.Cell s.a y := by trop
  have j : s.Cell y s.b := by trop
  rw [← p.slice_image_all U] at eq
  rtrop [p.hl_slice_le_add U c.1 c.2.1, p.hl_slice_le_add U e.2.1 e.2.2,
    lo c,lo d,lo j,hf d c,hf e j]

end On
end RadialView
end OAI.NumberTheory.RankCircuits.Square
