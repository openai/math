module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI

import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Book
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ghost

/-!
# Models separating finite readings

Draw all paid variables as constants, and name an identity coordinate
by a ghost slot not forced to answer any request.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

open Ghost

lemma separate {B : Bank} [FiniteAPI B.geo] {A : AL} {x : State B.geo A.lab} {h}
    (hx : LowAll x h) :
    ∃ (m : Model B) (f : Ω → A), Cyl f ∧ ∀ (C : AL) (r : Em B.geo C) (g : A → C),
      (m.Read r (g ∘ f) ↔ Sees r x g) := by
  classical
  let q : Query B.geo := ⟨A,A,0,fun _ => A,fun i => Fin.elim0 i,fun _ => 0,∅⟩
  let f : Ω → A := q.ghost.eval
  let draw (a : A) : Ω := Function.update 0 q.slot a
  let y : Scene B.geo := ⟨A,x,draw,h,hx⟩
  let s := insert q.slot (used univ)
  have hf : ReadsOnly s f := ReadsOnly.eval (mem_insert _ _)
  let u : Stage B.geo := ⟨s,y.eval,subset_closure (mem_range_self y),by
    rintro r (e|hr)
    · obtain rfl := Query.injective_slot e
      exact ⟨q.read_input (fun i => Fin.elim0 i),fun _ _ ht => ht.elim⟩
    · exact (r.not_used _ hr).elim⟩
  obtain ⟨v,huv,hm⟩ := u.exists_max

  have eq (t : Test B.geo) (ht : ReadsOnly s t.f) :
      v.d t = 0 ↔ Sees t.r x (t.f ∘ draw) := by
    rw [huv.2 t ht]; exact Scene.eval_eq_zero
  have zero (t : Test B.geo) (ht : Uses univ t.f) : v.d t = 0 := by
    have e : t.f ∘ draw = fun _ => t.f 0 := funext fun _ =>
      ht.dependsOn fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi (q.not_used _)) _ _
    rw [eq t (ht.extend (subset_insert _ _)),e]
    exact Sees.const ..
  let m : Model B := ⟨v.d,v.sound,v.saturated (Stage.maximal_all onePoint hm),
    fun C f => zero (test (Em.c B.geo C 0) f),by
      intro D p k _ t ht
      obtain ⟨b,hb⟩ := (Board.eventually_mem ⟨D,p⟩).exists
      have hr : t ∈ rear B b k := ⟨_,hb,ht⟩
      exact zero t ((rear_reads _ hr).extend b.slots_used)⟩
  refine ⟨m,f,hf.cyl,fun C r g => ?_⟩
  have hh : v.d (test r (g ∘ f)) = 0 ↔ Sees r x ((g ∘ f) ∘ draw) := eq _ (hf.map g)
  rw [show (g ∘ f) ∘ draw = g from funext fun _ =>
    congrArg g (Function.update_self ..)] at hh
  exact ⟨fun h => hh.mp h.2,fun h => ⟨(hf.map g).cyl,hh.mpr h⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
