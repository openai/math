module
public import OAI.NumberTheory.RankCircuits.NSA.PouchLog

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Bits
public import OAI.NumberTheory.RankCircuits.NSA.Pouch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open NSA Growth

private theorem widen {A : Type} [CommRing A] {l : List A} {n t v : ℕ} (h : (1+t)*n ≤ v)
    {x y} (p : x ∈ bits n l) (q : y ∈ bits n l) :
    x + t*y ∈ bits v l := by
  induction l generalizing x y with
  | nil =>
    rw [bits] at *
    obtain ⟨i,r,rfl⟩ := p
    obtain ⟨j,s,rfl⟩ := q
    exact ⟨i+t*j, by nlinarith, by push_cast; rfl⟩
  | cons a l ih =>
    rw [bits] at p q ⊢
    obtain ⟨_,b,_,c,rfl⟩ := p
    obtain ⟨_,d,_,e,rfl⟩ := q
    exact ⟨_,ih b d,_,ih c e,by ring⟩

structure Surface where
  R : Type
  [ring : CommRing R]
  colors : List Rˣ

attribute [instance] Surface.ring

abbrev Panel := Hy Surface

namespace Panel

variable (p : Panel)

@[internal] def hue : Obj := ★(p.R)
instance : Add p.hue := ⟨fun x y => ★(x + y)⟩
instance : Mul p.hue := ⟨fun x y => ★(x*y)⟩
instance : Sub p.hue := ⟨fun x y => ★(x-y)⟩
instance : One p.hue := ⟨★(1)⟩
instance : Zero p.hue := ⟨★(0)⟩
@[internal] def nat (k : ℕˢ) : p.hue := ★((k:p.R))
@[internal] def unit (x : p.hue) := ★(IsUnit x)

@[internal] def d : ℕˢ := ★(p.colors.length)
@[internal] def color (i : HFin p.d) : p.hue := ★((p.colors[i.val] : p.R))
@[internal] def m := 2*p.d + 4

@[internal] def vivid := ★(Full (p.colors.map Units.val))

/-- Leaves of color interpolations are ordinary numerals up to m^d. -/
@[internal] def ready (j : ℕˢ) (x : p.hue) :=
  ★[m := p.m](x ∈ bits (m^j) ((p.colors.drop j).map Units.val))

theorem start (v : p.vivid) (x) : p.ready 0 x := by standardize with v; simpa using v x

theorem finish {x} (h : p.ready p.d x) :
    ∃ n : ℕˢ, n ≤ p.m ^ p.d ∧ p.nat n = x := by
  standardize with h
  rw [List.drop_length,List.map_nil,bits] at h
  exact h

abbrev State := (fixed ℕ) ×ᵢ p.hue

theorem transition :
    ∃ f : p.State ⟶ᵢ HFin p.m ⟶ᵢ p.State,
      ∀ (s : p.State), ifst s < p.d → p.ready (ifst s) (isnd s) →
        ∃ i a b, a + p.color i * b = isnd s ∧
        ∀ t, ifst (f s t) = ifst s + 1 ∧ p.ready (ifst (f s t)) (isnd (f s t)) ∧
          a + p.nat (hval t) * b = isnd (f s t) := by
  standardize
  push_cast
  let m := 2*p.colors.length+4
  let ok (s : ℕ × p.R) := s.2 ∈ bits (m ^ s.1) ((p.colors.drop s.1).map Units.val)
  let condition (s : ℕ × p.R) (g : Fin m → ℕ × p.R) :=
    s.1 < p.colors.length → ok s →
      ∃ (i : Fin p.colors.length) (a b : p.R), a + (p.colors[i.val] : p.R) * b = s.2 ∧
        ∀ t, (g t).1 = s.1 + 1 ∧ ok (g t) ∧ a + t.val * b = (g t).2
  change ∃ f : ℕ × p.R → Fin m → ℕ × p.R, ∀ s, condition s (f s)
  refine Classical.skolem.mp ?_
  unfold condition ok
  rintro ⟨j,x⟩
  by_cases hj : j < p.colors.length
  · dsimp only
    by_cases h : x ∈ bits ((2*p.colors.length+4)^j) ((p.colors.drop j).map Units.val)
    · rw [List.drop_eq_getElem_cons hj,List.map_cons,bits] at h
      obtain ⟨a,c,b,e,rfl⟩ := h
      exact ⟨fun t => (j+1,a+t.val*b),fun _ _ =>
        ⟨⟨j,hj⟩,_,_,rfl,fun t =>
         ⟨rfl,widen (by dsimp only; rw [pow_succ,mul_comm]; gcongr; have := t.isLt; omega) c e,rfl⟩⟩⟩
    · exact ⟨fun _ => (j,x),fun _ h' => (h h').elim⟩
  · exact ⟨fun _ => (j,x),fun hj' => (hj hj').elim⟩

end Panel

end OAI.NumberTheory.RankCircuits.SQ.Sampling
