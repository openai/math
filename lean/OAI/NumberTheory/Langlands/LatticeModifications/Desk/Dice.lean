module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Cut

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Desk
open Collapse

/-- A queue of regions still to process. Waste has been ruled
out on the current branch. The large cover margin pays for
peeling, so nothing is left at the end. -/
structure Queue (P : Desk) (s : P.Script) (n : ℕ) (r : List P.E) (m : ℕ) where
  todo : List P.E
  length : todo.length = m
  label : ∀ a ∈ todo, ∃ b, P.Formula s [a] b
  waste : List P.E
  void : ∀ a ∈ waste, ∃ x ∈ r, P.apart x a
  mass : ∃ z, ((n+1)*m+1) • P.top + z = waste.sum + todo.sum

variable {P Q : Desk} {n m : ℕ} {s : P.Script} {r : List P.E}

def Hom.queue (f : P.Hom Q) (t : f.depth P.top = Q.top)
    (x : P.Queue s n r m) : Q.Queue (f.script s) n (r.map f.depth) m where
  todo := x.todo.map f.depth
  length := by simp [x.length]
  label := by
    intro _ h
    obtain ⟨_,a,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,b⟩ := x.label _ a
    exact ⟨_,f.formula b⟩
  waste := x.waste.map f.depth
  void := by
    intro _ h
    obtain ⟨_,a,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,b,c⟩ := x.void _ a
    exact ⟨_,List.mem_map_of_mem b,f.apart c⟩
  mass := by
    obtain ⟨z,g⟩ := x.mass
    exact ⟨f.depth z, by rw [← t, ← map_nsmul, ← map_add,g,map_add,map_list_sum,map_list_sum]⟩


lemma Queue.empty (x : P.Queue s n r 0) : P.Diced s n r 0 := by
  have h : x.todo = [] := by simpa using x.length
  obtain ⟨z,g⟩ := x.mass
  have c : Dom P.top x.waste.sum := ⟨1,z, by simpa [h] using g⟩
  refine .leaf (a:=0) ?_
  intro d _ _
  refine .byCover _ ⟨d,List.mem_cons_self,(P.dom_top d).trans c⟩ ?_
  intro _ h
  obtain ⟨_,i,a⟩ := x.void _ h
  exact (.apart a _ : P.ZeroOn _ _).larger (by simp [i])

lemma Queue.step (p : P.Sharp) (x : P.Queue s n r (m+1))
    {a l} (e : x.todo = a :: l) (y : P.Slice n a) :
    P.Diced s n (y.strip.yes 0 :: r) m ∧
    Nonempty (P.Queue s n (y.strip.no n :: r) m) := by
  constructor
  · obtain ⟨b,h⟩ := x.label a (by simp [e])
    refine .leaf (h.mono ?_)
    intro _ hi
    obtain rfl : _ = a := List.mem_singleton.mp hi
    exact ⟨_,List.mem_cons_self,y.dom⟩
  refine ⟨⟨l, by simpa [e] using x.length, ?_, y.rest :: x.waste, ?_, ?_⟩⟩
  · intro _ h; exact x.label _ (by simp [e,h])
  · intro _ h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,List.mem_cons_self,y.apart⟩
    obtain ⟨_,i,b⟩ := x.void _ h
    exact ⟨_,List.mem_cons_of_mem _ i,b⟩
  · obtain ⟨z,g⟩ := x.mass
    obtain ⟨u,h⟩ := y.cost
    use z+u
    rw [List.sum_cons]
    apply p.cancel (a:=(n+1) • P.top)
    rw [← add_assoc, ← add_smul, show n+1+((n+1)*m+1)=(n+1)*(m+1)+1 by ring,
      ← add_assoc, g, e, List.sum_cons, ← add_assoc ((n+1) • P.top),
      ← add_assoc ((n+1) • P.top), ← h]
    ac_rfl

lemma Station.plan (A : Station) (i : A.I) {s r} (x : (A.desk i).Queue s n r m) :
    ∃ j, ∃ f : Hom (A.desk i) (A.desk j), A.hop f ∧
      (A.desk j).Diced (f.script s) n (r.map f.depth) m := by
  induction m generalizing i with
  | zero =>
    exact ⟨i,_,A.id i, by simpa using x.empty⟩
  | succ m ih =>
    have := x.length
    cases e : x.todo with
    | nil => simp [e] at this
    | cons a l =>
      obtain ⟨j,f,h,⟨y⟩⟩ := A.slice n i a
      obtain ⟨u,⟨v⟩⟩ := (f.queue (A.top h) x).step (A.sharp j)
        (l:=l.map f.depth) (by simp [Hom.queue,e]) y
      obtain ⟨k,g,b,w⟩ := ih j v
      refine ⟨k,g.comp f,A.comp b h,?_⟩
      rw [Hom.script_comp]
      have := Diced.node (g.strip (A.top b) y.strip) (g.diced (A.top b) u) w
      rw [List.map_map] at this
      exact this


lemma Sound.queue (h : P.Sound s) (n r) :
    Nonempty (P.Queue s n r s.length) := by
  obtain ⟨p,z,g⟩ := h.cover
  let N := (n+1)*s.length+1
  let u := DistribSMul.toAddMonoidHom P.E (N*p)
  refine ⟨⟨(s.map Prod.fst).map u, by simp, ?_, [], by simp, ?_⟩⟩
  · intro a ha
    obtain ⟨_,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨d,b⟩,hk,rfl⟩ := List.mem_map.mp hi
    use b
    intro e _ i
    refine (h.overlap i hk).mono ?_
    intro _ hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨_,List.mem_cons_self,.refl _⟩
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨u _, by simp, N*p, 0, add_zero _⟩
  · use N • z
    rw [List.sum_nil,zero_add, ← map_list_sum, ← smul_add,g, ← mul_smul]
    rfl

theorem Station.dice (A : Station) (i : A.I) {s} (h : (A.desk i).Sound s) (n : ℕ) :
    ∃ j, ∃ f : Hom (A.desk i) (A.desk j), A.hop f ∧
      (A.desk j).Diced (f.script s) n [] s.length :=
  A.plan i (h.queue n []).some

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications
