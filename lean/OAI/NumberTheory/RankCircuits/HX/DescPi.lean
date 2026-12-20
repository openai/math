/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.WirePi
public import OAI.NumberTheory.RankCircuits.HX.PiMap

/-!
# External maps on products
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I : NSA.Obj.{0}} [G.Small I]
variable {X Y Z : C.Obj} {A B : I → C.Obj}


namespace Descends
open Obj

section
variable {f : ∀ i, kx.Arr X.wire (A i).wire}

theorem tuple (h : ∀ i, Descends X (A i) (f i))
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    Descends X (Πₕ i, A i) (Knobs.tuple f) := by
  apply mk'
  · intro x hx
    rw [pi_num,Zone.mem_pi]
    intro i; rw [Pin.eval_act_tuple]; exact (h i).num hx
  · intro x hx
    rw [pi_den,Zone.mem_pi]
    intro i; rw [Pin.eval_act_tuple]; exact (h i).den hx

theorem hom_tuple (h : ∀ i, Descends X (A i) (f i))
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    (tuple h hA hf).hom = Hom.pi (fun i => (h i).hom) := by
  ext x i; rw [Hom.eval_pi]
  induction x using El.ind with | view p hp =>
  simp (disch := licit)

end


section

variable {f : ∀ i, kx.Arr (A i).wire (B i).wire}

theorem block (h : ∀ i, Descends (A i) (B i) (f i))
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hf : Legal f := by legal) :
    Descends (Πₕ i, A i) (Πₕ i, B i) (Knobs.block f) :=
  tuple (fun i => (h i).comp (eval A i))

theorem hom_block (h : ∀ i, Descends (A i) (B i) (f i))
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hf : Legal f := by legal) :
    (block h hA hB hf).hom = Hom.block (fun i => (h i).hom) := by
  ext x i; rw [Hom.eval_block]
  induction x using El.ind with | view p hp =>
  simp (disch := licit)

end

theorem single (A : I → C.Obj) (i : I) (hA : Legal A := by legal) :
    Descends (A i) (Πₕ i, A i) (Knobs.single (fun i => (A i).wire) i) := by
  apply mk' <;> intro x hx
  · rw [pi_num,Zone.mem_pi]
    intro j; by_cases h : j = i
    · subst j; rwa [Pin.eval_act_single_self]
    · rw [Pin.eval_act_single_of_ne h]; simp
  · rw [pi_den,Zone.mem_pi]
    intro j; by_cases h : j = i
    · subst j; rwa [Pin.eval_act_single_self]
    · rw [Pin.eval_act_single_of_ne h]; simp


theorem hom_single {i : I} (hA : Legal A := by legal) :
    (single A i hA).hom = Hom.single A i := by
  ext x j
  induction x using El.ind with | view p hp =>
  by_cases h : j = i
  · subst j; simp (disch := licit)
  · rw [Hom.eval_single_of_ne h]
    simp
    rw [Pin.eval_act_single_of_ne h]
    simp

theorem codiag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) :
    Descends (Πₕ _ : I, X) X (Knobs.codiag I X.wire) where
  num_image := by rw [pi_num]; exact Zone.image_codiag_le ..
  den_image := Zone.image_codiag_le ..

end Descends

namespace Hom

def codiag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) :
    (Πₕ _ : I, X) ⟶ₕ X := (Descends.codiag I X).hom

@[legal] theorem legal_codiag : Legal (@codiag G kx C) := by unfold codiag; legal

@[simp] theorem codiag_single (i : I) (x : X.El s) :
    codiag I X (single (fun _ => X) i x) = x := by
  rw [← Descends.hom_single]
  induction x using Obj.El.ind with | view p hp =>
  have := G.small_hFinite I
  simp [codiag]
  rw [← act_comp, Knobs.Coherent.codiag_single]; simp

end Hom
end OAI.NumberTheory.RankCircuits.HX
