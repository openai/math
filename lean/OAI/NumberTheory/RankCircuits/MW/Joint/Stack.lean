module
public import OAI.NumberTheory.RankCircuits.MW.Joint.TicketJoin
public import OAI.NumberTheory.RankCircuits.HX.DescPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally Book Label Ticket IPred

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj} {I : NSA.Obj.{0}}

namespace Book.Label
variable [G.Small I] (b : B.Label (Πₕ _ : I, X)) (V : I → X.Sub)

open Classical in
def slot (s : IPred I) (i : I) := if i ∈ s then V i else ⊥

def stack (s : IPred I) : B.Ticket X :=
  b.send (Sub.pi (slot V s)) (Hom.codiag I X)

@[legal] theorem legal_slot : Legal (@slot G _ C) := by unfold slot; legal

@[legal] theorem legal_stack : Legal (@stack G _ C B) := by unfold stack; legal

structure Biprod (a : I → B.Label X) : Prop where
  eval (i) : b.Arrow (a i) (Hom.eval _ i)
  single (i) : (a i).Arrow b (Hom.single (fun _ => X) i)

variable {b} {a : I → B.Label X}

theorem Biprod.low (h : b.Biprod a) {s : IPred I} {i} (mem : i ∈ s)
    (lv : Legal V := by legal) :
    (a i).cut (V i) ≤ b.stack V s := by
  exact Factor.le ⟨_,h.single i,by
    intro o x hx
    change X.El _ at x; change x ∈ₕ V i at hx
    exact ⟨(Hom.single_mem_pi ..).mpr (by simpa [slot,mem] using hx),by
      change Hom.codiag I X (Hom.single (fun _ => X) i x) = Hom.id X x; simp⟩⟩

theorem Biprod.step (h : b.Biprod a) (i : I) (s : IPred I) (lv : Legal V := by legal) :
    b.stack V (plus i s) ≤ (a i).cut (V i) ⊔ b.stack V s := by
  classical
  let e := Hom.eval (fun _ => X) i
  let g := Hom.id _ + - (Hom.single (fun _ => X) i).comp e
  have l : Sub.pi (slot V (plus i s)) ≤ g.preimage (Sub.pi (slot V s)) := by
    rw [Sub.le_iff]
    intro x hx
    rw [Hom.mem_preimage, Sub.mem_pi]
    intro k
    have t := Sub.eval_mem hx k
    by_cases ne : k = i
    · subst k; simp (disch := licit) [g,e]
    · simpa (disch := licit) [Hom.eval_single,slot,ne,g,e] using t
  refine Factor.le ⟨e.pair g,
    (h.eval i).pair (b.arrow_id.add ((h.single i).comp (h.eval i)).neg),?_⟩
  intro o x hx
  change (e.pair g) x ∈ₕ (V i).prod (Sub.pi (slot V s)) ∧
    (Hom.id X).copair (Hom.codiag I X) ((e.pair g) x) = Hom.codiag I X x
  constructor
  · have z := l hx
    rw [Hom.mem_preimage] at z
    change x ∈ₕ Sub.pi (slot V (plus i s)) at hx
    have m : e x ∈ₕ V i := by simpa (disch := licit) [slot,e] using Sub.eval_mem hx i
    simp [z,m]
  · simp [g]

variable (b)

theorem stack_empty (P : B.Ticket X) : b.stack V emptyP ≤ P := by
  rw [stack,show slot V emptyP = fun _ => ⊥ by funext; simp [slot],Sub.pi_bot]
  refine Factor.le ⟨0,arrow_zero _ _,?_⟩
  intro o x hx
  have : x = 0 := Sub.mem_bot.mp hx
  subst x; simp

variable {b}

theorem Biprod.full (h : b.Biprod a)
    (sm : G.res (hcard I) ≼ₐ[B.r] 1) {P}
    (inc : ∀ i, (a i).cut (V i) ≤ P)
    (lv : Legal V := by legal) :
    b.stack V fullP ≤ P := by
  apply le_iff.mpr
  have : (b.stack V fullP).m P - (b.stack V emptyP).m P ≤ₐ[B.r] 0 := by
    rw [← telescope (fun s => (b.stack V s).m P)]
    focus_sum; intro i
    have t : b.stack V (plus i (past i)) ≤ b.stack V (past i) ⊔ P :=
      (h.step V i (past i)).trans (supLE ((inc i).trans sub₂) sub₁)
    trop only [charge t le_rfl]
  trop only [this,le_iff.mp (stack_empty b V P)]

theorem Biprod.bundle (h : b.Biprod a)
    (sm : G.res (hcard I) ≼ₐ[B.r] 1) (lv : Legal V := by legal) :
    TicketJoin (fun i => (a i).cut (V i)) (b.stack V) where
  legal := by legal
  low := h.low V
  high := by
    intro s P inc
    have t : b.stack V s = b.stack (slot V s) fullP := by
      unfold stack; rw [show slot (slot V s) fullP = slot V s by funext; simp [slot]]
    rw [t]
    refine h.full _ sm ?_
    intro i
    rw [slot]
    split
    · exact inc i ‹_›
    · exact botCut _ _

end Book.Label

end OAI.NumberTheory.RankCircuits.MW
