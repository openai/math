/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Thru

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

namespace Deck

variable (I : Deck)

/-- Equivalence to the fixed finite object. -/
def bridge : I ≃ fixed I := Equiv.ofBijective std ⟨std_injective, by
  intro i
  suffices ∀ s : Finset I, ★(i ∈ s) → ∃ j, std j = i from
    this .univ (by standardize; simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : ¬ ★(i ∈ (∅ : Finset I)) := by standardize; simp
    exact fun hi => (h hi).elim
  | @insert a s _ ih =>
    intro h
    have e : i = std a ∨ ★(i ∈ s) := by
      standardize with h; exact Finset.mem_insert.mp h
    exact e.elim (fun e => ⟨_,e.symm⟩) ih⟩

def decode := I.bridge.symm.toFun

@[legal] theorem legal_decode : Legal I.decode := by
  apply legal_fun
  intro P x hx
  change Plot (fun p => I.bridge (I.bridge.symm (x p)))
  simpa using hx

end Deck

namespace Setup.Bank

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (b : Bank k I)
theorem joint_eval (h : Pairwise fun i j => (b.s i).Apart (b.s j))
    (y : ∀ i, (z.X (b.s i)).El ⊤) :
    ∃ x, ∀ i, z.ev (b.s i) k.W.v x = y i := by
  let slot := fun j => b.s (I.decode j)
  let data := fun j => Deck.lookup y (I.decode j)
  have m : k.f.Mod (Scale.sum (fun j => b.μ (I.decode j))).val := by
    vfocus_sum; intro j; exact (b.μ_bounds _).2.1
  have onto := z.ev_pi_surj (s := slot) k.exp_width (by legal)
    (fun j => by unfold slot; xtrop only [b.good (I.decode j)])
    (fun i j ne => h (fun e => ne (I.bridge.symm.injective e)))
    (by
      change Scale.sum (fun j => b.μ (I.decode j)) ≤ _
      xrtrop only [m])
  obtain ⟨x,e⟩ := onto (Obj.El.pi data)
  refine ⟨x,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := I.bridge.symm.surjective i
  change z.ev (slot j) k.W.v x = data j
  rw [← Hom.eval_pi (f := fun j => z.ev (slot j) k.W.v),e,Obj.El.eval_pi (x := data)]

theorem joint_enter (h : Pairwise fun i j => (b.s i).Apart (b.s j))
    (y : ∀ i, (z.X (b.s i)).El ⊤) :
    ∃ x, ∀ i, k.enter (b.s i) x = y i := by
  choose x hx using fun i => k.enter_surj (b.good i) (y i)
  obtain ⟨t,e⟩ := b.joint_eval h (fun i => z.ev _ _ (x i))
  refine ⟨t,fun i => ?_⟩
  rw [← hx i,enter,Hom.comp_apply,Hom.comp_apply,e]

variable {b}

theorem mem_run {L : b.State} {Z} {t : (z.V k.W.v).El ⊤} :
    t ∈ₕ b.run L Z ↔ z.ev k.B k.W.v t ∈ₕ Z ∧ ∀ i, k.enter (b.s i) t ∈ₕ (L i).1 := by
  have e (f : I → (z.V k.W.v).Sub) (S : Finset I) :
      t ∈ₕ S.inf f ↔ ∀ i ∈ S, t ∈ₕ f i := by
    induction S using Finset.induction_on <;> simp_all
  simp [run,e,source]

theorem see_full {S} (h : b.Apart S) {L} (off : b.Off S L)
    {i} (hi : i ∈ S) :
    b.see L ⊤ i = (L i).1 := by
  apply le_antisymm (b.meet ..)
  rw [Sub.le_iff]
  intro x hx
  let y := Function.update (fun j : I => (0 : (z.X (b.s j)).El ⊤)) i x
  let sub : Bank k ⟨{j // j ∈ S}⟩ := ⟨fun j => b.s j.val, fun j => b.good _⟩
  obtain ⟨t,e⟩ := sub.joint_enter (fun {j w} ne => h j.property w.property
    (fun q => ne (Subtype.ext q))) (fun j => y j.val)
  have eq (j) (hj : j ∈ S) : k.enter (b.s j) t = y j := e ⟨j,hj⟩
  have hit : k.enter (b.s i) t = x := by rw [eq i hi]; exact Function.update_self ..
  refine Hom.mem_image.mpr ⟨t,mem_run.mpr ⟨Sub.mem_top,fun j => ?_⟩,hit⟩
  by_cases ne : j = i
  · subst j; rwa [hit]
  by_cases hj : j ∈ S
  · rw [eq j hj]
    unfold y; rw [Function.update_of_ne ne]
    exact Sub.zero_mem _
  · rw [off hj]
    exact Sub.mem_top

end Setup.Bank

end OAI.NumberTheory.RankCircuits.SQ
