/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Meet

/-!
# Maps into hyperproducts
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


namespace Hom
open Obj

def piGraph (f : ∀ i, X ⟶ₕ A i) : (X ×ₕ Πₕ i, A i).Sub :=
  ⋀ₕ i, ((id X).prod (eval A i)).preimage (f i).graph

@[legal] theorem legal_piGraph : Legal (@piGraph G kx C) := by unfold piGraph; legal

variable {f : ∀ i, X ⟶ₕ A i}

theorem mem_piGraph [s.q.Small I] {x : X.El s} {y : (Πₕ i, A i).El s}
    (hA : Legal A) (hf : Legal f) :
    x.pair y ∈ₕ piGraph f ↔ ∀ i, f i x = y.eval i := by
  simp (disch := licit) [piGraph]

theorem isGraph_piGraph (hA : Legal A) (hf : Legal f) :
    (piGraph f).IsGraph ⊤ where
  total x := ⟨El.pi (fun i => f i x), by simp (disch := licit) [mem_piGraph]⟩
  single := by
    intro x y z hy hz; rw [mem_piGraph hA hf] at hy hz
    ext i; rw [← hy, ← hz]

open Classical in
/-- Map into a product. -/
def pi (f : ∀ i, X ⟶ₕ A i) : X ⟶ₕ Πₕ i, A i :=
  if h : Legal A ∧ Legal f then (piGraph f).toHom (isGraph_piGraph h.1 h.2) else 0

@[legal] theorem legal_pi : Legal (@pi G kx C) := by
  legal_intro T I hI m hm X hX A hA f hf
  simp only [pi, dite_eq_left (And.intro (hA.legal _) (hf.legal _))]
  legal


theorem graph_pi (hA : Legal A := by legal) (hf : Legal f := by legal) :
    (pi f).graph = piGraph f := by
  rw [pi, dite_eq_left ⟨hA,hf⟩]
  rfl

@[simp] theorem eval_comp_pi {i : I}
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    (eval A i).comp (pi f) = f i := by
  ext x
  have hx : x.pair (pi f x) ∈ₕ (pi f).graph := by simp
  rw [graph_pi, mem_piGraph hA hf] at hx
  simpa using (hx i).symm

@[simp] theorem eval_pi {x : X.El s} {i : I}
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    (pi f x).eval i = f i x := by
  rw [← eval_apply, ← comp_apply, eval_comp_pi]

theorem pi_apply [s.q.Small I] {x : X.El s}
    (hA : Legal A := by legal) (hf : Legal f := by legal) :
    pi f x = El.pi (fun i => f i x) := by
  ext; simp (disch := licit)

theorem pi_ext {f g : X ⟶ₕ Πₕ i, A i}
    (h : ∀ i, (eval A i).comp f = (eval A i).comp g) : f = g := by
  ext x i
  simpa using congrArg (fun k => k x) (h i)

theorem pi_eta (f : X ⟶ₕ Πₕ i, A i) (hA : Legal A := by legal) :
    pi (fun i => (eval A i).comp f) = f := by
  ext; simp (disch := licit)


/-- Coordinatewise (block diagonal) map. -/
def block (f : ∀ i, A i ⟶ₕ B i) : (Πₕ i, A i) ⟶ₕ (Πₕ i, B i) :=
  pi fun i => (f i).comp (eval A i)

@[legal] theorem legal_block : Legal (@block G kx C) := by unfold block; legal

section

variable {g : ∀ i, A i ⟶ₕ B i}

@[simp] theorem eval_block {x : (Πₕ i, A i).El s} {i : I}
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hg : Legal g := by legal) :
    (block g x).eval i = g i (x.eval i) := by simp (disch := licit) [block]

theorem preimage_block_pi {V : ∀ i, (B i).Sub}
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hg : Legal g := by legal) (hV : Legal V := by legal) :
    (block g).preimage (Sub.pi V) = Sub.pi fun i => (g i).preimage (V i) := by
  ext; simp (disch := licit)

theorem image_block_pi {U : ∀ i, (A i).Sub}
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hg : Legal g := by legal) (hU : Legal U := by legal) :
    (block g).image (Sub.pi U) = Sub.pi fun i => (g i).image (U i) := by
  ext x
  rw [mem_image, Sub.mem_pi]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    rw [eval_block]
    exact mem_image_of_mem _ (Sub.eval_mem hy i)
  · intro hx
    obtain ⟨y,hy,k⟩ := lift_image g U x.eval hx
    refine ⟨El.pi y, ?_, ?_⟩
    · simp (disch := licit) [k]
    · ext; simp (disch := licit) [k]

theorem ker_block
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hg : Legal g := by legal) :
    (block g).ker = Sub.pi fun i => (g i).ker := by
  simpa using preimage_block_pi (g := g) (V := fun _ => ⊥)

theorem range_block
    (hA : Legal A := by legal) (hB : Legal B := by legal) (hg : Legal g := by legal) :
    (block g).range = Sub.pi fun i => (g i).range := by
  simpa (disch := licit) using image_block_pi (g := g) (U := fun _ => ⊤)

end

/-- Isomorphism for equal types. -/
def ofEq (h : X = Y) : X ⟶ₕ Y := by subst Y; exact id X

@[simp] theorem ofEq_rfl : ofEq (rfl : X = X) = id X := rfl

@[legal] theorem legal_ofEq : Legal (@ofEq G kx C) := by
  legal_intro T X hX Y hY h hh
  cases funext h
  simp only [ofEq_rfl]
  legal


open Classical in
/-- Single-coordinate injection. -/
def single (A : I → C.Obj) (i : I) : A i ⟶ₕ Πₕ j, A j :=
  pi fun j => if h : i = j then ofEq (congrArg A h) else 0

@[legal] theorem legal_single : Legal (@single G kx C) := by unfold single; legal

variable {i j : I} {x : (A i).El s}

@[simp] theorem eval_single_self (hA : Legal A := by legal) :
    (single A i x).eval i = x := by
  rw [single, eval_pi, dite_eq_left rfl]; simp

@[simp] theorem eval_single_of_ne (h : j ≠ i) (hA : Legal A := by legal) :
    (single A i x).eval j = 0 := by
  rw [single, eval_pi, dite_eq_right (Ne.symm h)]; simp

theorem eval_single [DecidableEq I] {x : X.El s} :
    (single (fun _ => X) i x).eval j = if j = i then x else 0 := by
  split
  · subst j; rw [eval_single_self]
  · exact eval_single_of_ne ‹_›


variable {U : ∀ i, (A i).Sub}

theorem preimage_single_pi (hA : Legal A := by legal) (hU : Legal U := by legal) :
    (single A i).preimage (Sub.pi U) = U i := by
  ext x
  rw [mem_preimage, Sub.mem_pi]
  constructor
  · intro h; simpa (disch := licit) using h i
  · intro hx j
    by_cases h : j = i
    · subst j; rwa [eval_single_self]
    · rw [eval_single_of_ne h]; simp

@[simp] theorem single_mem_pi (hA : Legal A := by legal) (hU : Legal U := by legal) :
    single A i x ∈ₕ Sub.pi U ↔ x ∈ₕ U i := by
  rw [← mem_preimage, preimage_single_pi]

theorem image_eval_pi (hA : Legal A := by legal) (hU : Legal U := by legal) :
    (eval A i).image (Sub.pi U) = U i := by
  ext x; rw [mem_image]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact Sub.eval_mem hy _, fun hx =>
    ⟨single A i x, (single_mem_pi ..).mpr hx, eval_single_self ..⟩⟩

end Hom
end OAI.NumberTheory.RankCircuits.HX
