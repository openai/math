module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.DiceDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Desk
open Collapse

structure Sharp (P : Desk) : Prop where
  cancel {a b c : P.E} : a+b = a+c → b = c
  symm {a b} : P.apart a b → P.apart b a
  apart {a b c} : P.apart a (b+c) ↔ P.apart a b ∧ P.apart a c

universe u

/-- A family of symbolic calculations closed under splitting up to refinement. -/
structure Station where
  I : Type u
  desk : I → Desk
  sharp (i) : (desk i).Sharp
  hop {i j} : Hom (desk i) (desk j) → Prop
  id (i) : hop (.id (desk i))
  comp {i j k} {f : Hom (desk i) (desk j)} {g : Hom (desk j) (desk k)} :
    hop g → hop f → hop (g.comp f)
  top {i j} {f : Hom (desk i) (desk j)} : hop f → f.depth (desk i).top = (desk j).top
  split (i) (a b : (desk i).E) :
    ∃ j, ∃ f : Hom (desk i) (desk j), hop f ∧
      ∃ c d e, f.depth a = c+d ∧ f.depth b = c+e ∧ (desk j).apart d e

variable {P Q : Desk} {n : ℕ}

def Hom.strip (f : P.Hom Q) (t : f.depth P.top = Q.top) (l : P.Strip n) :
    Q.Strip n where
  yes i := f.depth (l.yes i)
  no i := f.depth (l.no i)
  sum h := by rw [← map_add,l.sum h,t]
  gap h k := by
    obtain ⟨d,e,g⟩ := l.gap h k
    exact ⟨f.depth d, by rw [← map_add,e], by rw [← map_add,g]⟩
  buffer h k := f.apart (l.buffer h k)


lemma Hom.diced (f : P.Hom Q) (t : f.depth P.top = Q.top)
    {s r d} (h : P.Diced s n r d) :
    Q.Diced (f.script s) n (r.map f.depth) d := by
  induction h with
  | leaf u => exact .leaf (f.formula u)
  | node l _ _ y z => exact .node (f.strip t l) y z

/-- Peeling an amount by repeated splitting. -/
structure Slice (P : Desk) (n : ℕ) (a : P.E) where
  strip : P.Strip n
  dom : Dom (strip.yes 0) a
  rest : P.E
  apart : P.apart (strip.no n) rest
  cost : ∃ z, a+z = (n+1) • P.top + rest

def Hom.slice (f : P.Hom Q) (t : f.depth P.top = Q.top)
    {a} (x : P.Slice n a) :
    Q.Slice n (f.depth a) where
  strip := f.strip t x.strip
  dom := f.dom x.dom
  rest := f.depth x.rest
  apart := f.apart x.apart
  cost := by
    obtain ⟨z,h⟩ := x.cost
    exact ⟨f.depth z, by rw [← map_add,h,map_add,map_nsmul,t]⟩

def Strip.zero (c d : P.E) (g : P.top = c+d) : P.Strip 0 where
  yes _ := c
  no _ := d
  sum _ := g.symm
  gap _ _ := ⟨0, add_zero _, add_zero _⟩
  buffer := by intros; omega


def Strip.succ (p : P.Sharp) (l : P.Strip n) (c d : P.E)
    (e : l.yes n = c+d) (w : P.apart (l.no n) c) :
    P.Strip (n+1) where
  yes i := if i ≤ n then l.yes i else c
  no i := if i ≤ n then l.no i else l.no n + d
  sum {i} _ := by
    by_cases hi : i ≤ n
    · simp [hi,l.sum hi]
    · rw [ite_eq_right hi,ite_eq_right hi,add_comm (l.no n), ← add_assoc, ← e,l.sum le_rfl]
  gap {i j} h _ := by
    by_cases hj : j ≤ n
    · simpa [hj,h.trans hj] using l.gap h hj
    by_cases hi : i ≤ n
    · obtain ⟨z,y,t⟩ := l.gap hi le_rfl
      refine ⟨z+d, ?_, ?_⟩
      · rw [ite_eq_left hi,ite_eq_right hj,add_comm z, ← add_assoc, ← e,y]
      · rw [ite_eq_left hi,ite_eq_right hj, ← add_assoc,t]
    · exact ⟨0,by simp [hi,hj]⟩
  buffer {i j} h k := by
    have hi : i ≤ n := by omega
    by_cases hj : j ≤ n
    · simpa [hi,hj] using l.buffer h hj
    rw [ite_eq_left hi,ite_eq_right hj]
    obtain ⟨z,-,g⟩ := l.gap hi le_rfl
    rw [← g] at w
    exact p.symm (p.apart.mp (p.symm w)).1


def Slice.succ (p : P.Sharp) {a} (x : P.Slice n a) {c d e}
    (y : x.strip.yes n = c+d) (r : x.rest = c+e) (h : P.apart d e) :
    P.Slice (n+1) a where
  strip := x.strip.succ p c d y (p.apart.mp (by rw [← r]; exact x.apart) :
    _ ∧ P.apart _ e).1
  dom := by simpa [Strip.succ] using x.dom
  rest := e
  apart := by
    have v := x.apart
    rw [r] at v
    simpa [Strip.succ] using p.symm (p.apart.mpr ⟨p.symm (p.apart.mp v).2,p.symm h⟩)
  cost := by
    obtain ⟨z,v⟩ := x.cost
    use z + (d + x.strip.no n)
    rw [← add_assoc,v,r,add_assoc,add_right_comm c,← add_assoc c,← y,
      x.strip.sum le_rfl, ← add_assoc, ← succ_nsmul]

namespace Station
variable (A : Station)

lemma slice (n) (i : A.I) (a : (A.desk i).E) :
    ∃ j, ∃ f : Hom (A.desk i) (A.desk j),
      A.hop f ∧ Nonempty ((A.desk j).Slice n (f.depth a)) := by
  induction n with
  | zero =>
    obtain ⟨j,f,h,c,d,e,g,r,k⟩ := A.split i (A.desk i).top a
    rw [A.top h] at g
    refine ⟨j,f,h,⟨⟨.zero c d g,?_,e,k,?_⟩⟩⟩
    · exact ⟨1,e, by simp [r,Strip.zero]⟩
    · exact ⟨d, by simpa [r,g] using add_right_comm c e d⟩
  | succ n ih =>
    obtain ⟨j,f,h,⟨x⟩⟩ := ih
    obtain ⟨k,g,u,c,d,e,y,r,v⟩ := A.split j (x.strip.yes n) x.rest
    exact ⟨k,g.comp f,A.comp u h,⟨(g.slice (A.top u) x).succ (A.sharp k) y r v⟩⟩

end Station
end Desk
end OAI.NumberTheory.Langlands.LatticeModifications
