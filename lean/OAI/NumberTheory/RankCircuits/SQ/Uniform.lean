/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Tally.Arithmetic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ

open NSA Tally
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale} {I J : NSA.Obj.{0}}

theorem prod_ne [Nonempty I] [Nonempty J] : Nonempty ((I ×ᵢ J) : NSA.Obj) :=
  ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩

theorem arr_ne [Nonempty J] : Nonempty ((I ⟶ᵢ J) : NSA.Obj) :=
  ⟨iconst _ Classical.ofNonempty⟩

attribute [local instance] prod_ne

variable [fi : HFinite I] [fj : HFinite J] [Nonempty I] [Nonempty J]

abbrev avg : (I → G.R) → G.R := rexpect (HDist.unif I)

variable [Testable I] [Testable J]

@[legal] theorem legal_avg : Legal (avg (G:=G) (I:=I)) := by
  unfold avg
  legal

omit [Testable J] in
theorem map_unif (e : I → J) (he : Function.Bijective e)
    (le : Legal e := by legal) :
    HDist.map (HDist.unif I) e = HDist.unif J := by
  obtain ⟨e,rfl⟩ := le.internal
  have h₁ : ∀ i j, e i = e j → i = j := fun _ _ h => he.1 h
  have h₂ : ∀ j, ∃ i, e i = j := he.2
  apply HDist.measure_inj
  standardize with h₁ h₂ fi fj
  apply FMeasure.ext
  funext f
  simp only [FProb.map, FMeasure.eval_map, FProb.eval_uniform, ← Finset.expect_eq_sum_div_card]
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  exact Fintype.expect_bijective e ⟨fun {x y} => h₁ x y,h₂⟩ _ _ fun _ => rfl

omit [Testable I] [Testable J] in
theorem prod_unif :
    HDist.unif (I ×ᵢ J) = HDist.prod (HDist.unif I) (HDist.unif J) := by
  apply HDist.measure_inj
  standardize with fi fj
  apply FMeasure.ext
  funext f
  simp only [FProb.prod, FMeasure.eval_prod, FProb.eval_uniform, ← Finset.expect_eq_sum_div_card]
  rw [← Finset.expect_product]
  congr 1
  ext
  simp

theorem avg_bij (f : J → G.R) (e : I → J) (he : Function.Bijective e)
    (lf : Legal f := by legal) (le : Legal e := by legal) :
    avg (fun i => f (e i)) = avg f := by
  unfold avg
  rw [← rexpect_map _ le lf, map_unif e he le]

theorem avg_prod (f : (I ×ᵢ J) → G.R) (lf : Legal f := by legal) :
    avg f = avg (fun i => avg (fun j => f (ipair i j))) := by
  unfold avg
  rw [prod_unif, rexpect_prod _ _ lf]

/-- A resampling identity. `draw` reads a component of the random
state in `I`, with `write` the operation of overwriting the component.
`f` can depend on this component via its last argument only. -/
theorem avg_refresh
    (draw : I → J) (write : I → J → I)
    (read : ∀ i j, draw (write i j) = j)
    (undo : ∀ i j, write (write i j) (draw i) = i)
    (f : I → J → G.R) (hf : ∀ i j, f (write i j) j = f i j)
    (ld : Legal draw := by legal) (lw : Legal write := by legal)
    (lf : Legal f := by legal) :
    avg (fun i => f i (draw i)) = avg (fun i => avg (f i)) := by
  let e : (I ×ᵢ J) → (I ×ᵢ J) :=
    fun p => ipair (write (ifst p) (isnd p)) (draw (ifst p))
  have he : Function.Involutive e := fun p => by
    simp [e,undo,read]
  have h := avg_bij (fun p => f (ifst p) (draw (ifst p))) e he.bijective
  rw [avg_prod (fun p => f (ifst (e p)) (draw (ifst (e p)))),
      avg_prod (fun p : I ×ᵢ J => f (ifst p) (draw (ifst p)))] at h
  simpa only [e, ifst_ipair,isnd_ipair,read,hf,avg,rexpect_const] using h.symm

end OAI.NumberTheory.RankCircuits.SQ
