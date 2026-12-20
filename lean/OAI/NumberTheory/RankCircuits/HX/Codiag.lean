/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Pi
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

/-!
# Codiagonal and wire sums
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

variable {I : NSA.Obj.{0}}

namespace Zone

/-- Product of copies of a zone folds down into the zone.
Indeed, for a partial sum wire map, its image together with
the zone does not grow when adding an index. Use the dimension
as a potential for telescoping. -/
theorem image_codiag_le (I : NSA.Obj.{0}) [G.Small I] (U : C.Zone A) :
    (pi (fun _ : I => U)).image (Knobs.codiag I A) ≤ U := by
  have := G.small_hFinite I
  let P := pi (fun _ : I => U)
  let Z (p : IPred I) := U ⊔ P.image (Knobs.subtotal A p)
  have step (p : IPred I) (i : I) (hi : i ∉ p) : Z (IPred.plus i p) ≤ Z p := by
    apply sup_le le_sup_left
    rw [image_le_iff]
    intro x hx
    rw [Knobs.Coherent.subtotal_plus A hi, act_add_map, Pin.act_eval]
    exact mem_sup.mpr ⟨_,eval_mem hx i,_,act_mem_image _ hx,rfl⟩
  have bot : Z IPred.emptyP ≤ U := by
    apply sup_le le_rfl
    rw [image_le_iff]
    simp
  have eq : U = Z IPred.fullP := by
    apply eq_of_le_of_dim_ge le_sup_left
    exact (ipred_telescope (fun p => (Z p).dim)
      (fun p i hi => dim_mono (step p i hi))).trans (dim_mono bot)
  exact le_trans (b := Z IPred.fullP) le_sup_right eq.ge

end Zone

def Pin.sum [s.q.Small I] (x : I → C.Pin s A) : C.Pin s A :=
  C.act (Knobs.codiag I A) (Pin.pi x)

scoped notation3 "∑ₚ " (...) ", " r:67:(scoped f => Pin.sum f) => r


namespace Pin

@[legal] theorem legal_sum : Legal (@sum G kx C s) := by
  legal_intro J A hA I hI m _hm x hx
  have : ∀ j, G.Small (I j) := fun j => s.small _
  unfold sum; legal

variable [s.q.Small I] {x y : I → C.Pin s A}

theorem sum_congr (h : ∀ i, x i = y i) : (∑ₚ i, x i) = ∑ₚ i, y i :=
  congrArg sum (funext h)

@[simp] theorem sum_zero : (∑ₚ _ : I, (0 : C.Pin s A)) = 0 := by
  simp (disch := licit) [sum]

theorem sum_add (hx : Legal x := by legal) (hy : Legal y := by legal) :
    (∑ₚ i, (x i + y i)) = (∑ₚ i, x i) + ∑ₚ i, y i := by
  unfold sum
  rw [← act_add]
  exact congrArg _ (pi_ext (by simp (disch := licit)))

theorem sum_neg (hx : Legal x := by legal) :
    (∑ₚ i, -x i) = -(∑ₚ i, x i) := by
  unfold sum; rw [← act_neg]
  exact congrArg _ (pi_ext (by simp (disch := licit)))

theorem sum_sub (hx : Legal x := by legal) (hy : Legal y := by legal) :
    (∑ₚ i, (x i - y i)) = (∑ₚ i, x i) - ∑ₚ i, y i := by
  simp (disch := licit) [sub_eq_add_neg,sum_add,sum_neg]

end Pin


theorem Zone.sum_mem [s.q.Small I] {U : C.Zone A} {x : I → C.Pin s A}
    (h : ∀ i, x i ∈ₕ U) (hx : Legal x := by legal) :
    (∑ₚ i, x i) ∈ₕ U := by
  have := s.small I
  apply image_codiag_le I U
  apply act_mem_image
  simpa (disch := licit)

end OAI.NumberTheory.RankCircuits.HX
