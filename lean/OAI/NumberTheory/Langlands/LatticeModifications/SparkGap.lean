module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
import OAI.NumberTheory.Langlands.Cube.Sign
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AbelBipro

/-!
# The square of a differential with mixers

Vanishing checked locally at a (possibly partial) layer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Mirror Cube
open scoped Ac
variable {n : ℕ}
namespace Fire

section
variable {s t u v : Vtx n}

def Braid (s t u v : Vtx n) :=
  ∃ i j, i ≠ j ∧ Step s t i ∧ Step t u j ∧ Step s v j ∧ Step v u i

lemma routes (a : Edge s t) (b : Edge t u) (c : Edge s v) (d : Edge v u) (e : t ≠ v) :
    Braid s t u v := by
  obtain ⟨i,a⟩ := a.step
  obtain ⟨j,b⟩ := b.step
  obtain ⟨k,c⟩ := c.step
  obtain ⟨l,d⟩ := d.step
  have ij : i ≠ j := by rintro rfl; simpa [a.tgt] using b.src
  have ik : i ≠ k := by
    rintro rfl
    apply e; funext m
    by_cases h : m = i
    · rw [h,a.tgt,c.tgt]
    · rw [← a.same _ h,c.same _ h]
  have il : i = l := by
    by_contra h
    exact a.ne (by rw [c.same _ ik,d.same _ h,b.same _ ij])
  subst l
  have jk : j = k := by
    by_contra h
    exact b.ne (by rw [← a.same _ ij.symm,c.same _ h,d.same _ ij.symm])
  subst k
  exact ⟨_,_,ij,a,b,c,d⟩
end

section
variable {C : Ac} {X : Vtx n → C} (f : ∀ s t, Edge s t → Mor (X s) (X t))

lemma signs_layer (k) (s : Layer n k) (u : Vtx n) :
    ∑ t : Layer n (k+1), sign s.val t * sign t.val u = 0 := by
  have h := (Fintype.sum_subtype_add_sum_subtype (fun t => level t = k+1)
    (fun t => sign s.val t * sign t u)).trans (sign_sign s.val u)
  have z : (∑ t : {t : Vtx n // level t ≠ k+1}, sign s.val t * sign t.val u) = 0 := by
    apply Finset.sum_eq_zero; intro t _
    rw [sign_zero (fun e => t.property (by rw [e.level,s.property])),zero_mul]
  rw [z,add_zero] at h
  exact h

lemma variants {s t : Vtx n} (h : Edge s t) : sign s t = 1 ∨ sign s t = -1 :=
  sq_eq_one_iff.mp ((sq _).trans h.sign_sq)

lemma sq_layer (k)
    (h : ∀ {s t u v : Vtx n} (a : Edge s t) b c d, level s = k → Braid s t u v →
      f s t a ≫ₐ f t u b = f s v c ≫ₐ f v u d) :
    diff X f k ≫ₐ diff X f (k+1) = 0 := by
  apply bipro.ext; intro u s
  rw [bipro.entry_seq,bipro.entry_zero]
  have : ∃ g, ∀ (t : Vtx n) a b, f s t a ≫ₐ f t u b = g := by
    by_cases p : ∃ t, Edge s.val t ∧ Edge t u.val
    · obtain ⟨v,c,d⟩ := p
      refine ⟨f s v c ≫ₐ f v u d,fun t a b => ?_⟩
      by_cases e : t = v
      · subst v; rfl
      · exact h a b c d s.property (routes a b c d e)
    · exact ⟨0,fun t a b => (p ⟨_,a,b⟩).elim⟩
  obtain ⟨g,w⟩ := this
  rw [← zero_smul ℤ g,← signs_layer k s u,Finset.sum_smul]
  apply Finset.sum_congr rfl; intro t _
  rw [entry_diff,entry_diff]
  by_cases a : Edge s.val t.val
  · by_cases b : Edge t.val u.val
    · rw [inc_edge a,inc_edge b,← w _ a b]
      rcases variants a with i|i <;> rcases variants b with j|j <;> simp [i,j]
    · simp [inc_zero b,sign_zero b]
  · simp [inc_zero a,sign_zero a]

end
end Fire

variable {N : Ac.{0}} [Tensor N]

namespace Mirror
open RotorSet

def commute {P Q D : N} (x : Mor D (P ⊗ₒ D)) (y : Mor D (Q ⊗ₒ D)) :=
  x ≫ₐ P ◁ₐ y ≫ₐ (tAssoc ..).inv ≫ₐ (tBraid ..).hom ▷ₐ D =
    y ≫ₐ Q ◁ₐ x ≫ₐ (tAssoc ..).inv

section
variable {P Q D E : N} {x : Mor D (P ⊗ₒ D)} {y : Mor D (Q ⊗ₒ D)}
  {x' : Mor E (P ⊗ₒ E)} {y' : Mor E (Q ⊗ₒ E)}

lemma plug_carries {f : Mor D E} (h : Carries f x x') (u : Carries f y y') :
    Carries f (x ≫ₐ P ◁ₐ y ≫ₐ (tAssoc ..).inv) (x' ≫ₐ P ◁ₐ y' ≫ₐ (tAssoc ..).inv) := by
  unfold Carries at *
  rw [raₐ% h,← raₐ% wl_seq,u]
  strings

lemma commute_carries (e : IsoA D E) (h : Carries e.hom x x') (u : Carries e.hom y y')
    (g : commute x' y') : commute x y := by
  apply (((tLeft (Q ⊗ₒ P)).iso e).hom_isIso.cancel_right).mp
  change (_ ≫ₐ _) ≫ₐ (Q ⊗ₒ P) ◁ₐ e.hom = _ ≫ₐ (Q ⊗ₒ P) ◁ₐ e.hom
  rw [← plug_carries u h,← g]
  have v := plug_carries h u
  unfold Carries at v
  rw [raₐ% v]
  strings

lemma commute_last (x : Mor D (P ⊗ₒ D)) (y : Mor E (Q ⊗ₒ E)) :
    commute (Mixer.last x E) (pad y D) := by
  simp only [commute,Mixer.last,pad,carry]
  strings

end

lemma Mixer.Runs.comm {α : Type} {P : α → N} {r : Mixer P} {ρ x} (h : r.Runs ρ x)
    {i j} (ij : i ≠ j) :
    commute (r.send i) (r.send j) := by
  obtain ⟨_,e,u,w⟩ := h.split i
  obtain ⟨_,v⟩ := w j ij.symm
  exact commute_carries e u v (commute_last ..)

end Mirror

namespace Fire

open Palet

section
variable {X Y Z P Q R D : N}

def series (x : Mor D (P ⊗ₒ D)) (y : Mor D (Q ⊗ₒ D)) (p : Mor (P ⊗ₒ Q) R) :=
  x ≫ₐ P ◁ₐ y ≫ₐ (tAssoc ..).inv ≫ₐ p ▷ₐ D

lemma plug_series (x : Mor D (P ⊗ₒ D)) (y : Mor D (Q ⊗ₒ D))
    (f : Mor (X ⊗ₒ P) Y) (g : Mor (Y ⊗ₒ Q) Z)
    {p : Mor (P ⊗ₒ Q) R} {k : Mor (X ⊗ₒ R) Z}
    (h : f ▷ₐ Q ≫ₐ g = (tAssoc ..).hom ≫ₐ X ◁ₐ p ≫ₐ k) :
    plug x f ≫ₐ plug y g = plug (series x y p) k := by
  let d : Mor D ((P ⊗ₒ Q) ⊗ₒ D) := x ≫ₐ P ◁ₐ y ≫ₐ (tAssoc ..).inv
  calc
    _ = plug d ((tAssoc ..).inv ≫ₐ f ▷ₐ Q ≫ₐ g) := by simp only [d,plug]; strings
    _ = _ := by rw [h]; simp only [d,plug,series]; strings

lemma series_comm {x : Mor D (P ⊗ₒ D)} {y : Mor D (Q ⊗ₒ D)} (h : commute x y)
    {p : Mor (P ⊗ₒ Q) R} {q : Mor (Q ⊗ₒ P) R}
    (e : p = (tBraid ..).hom ≫ₐ q) :
    series x y p = series y x q := by
  unfold series
  unfold commute at h
  rw [e,wr_seq,raₐ% h]

end

lemma wired_square {α : Type} [DecidableEq α] {b : Book N α} {G : Finset α}
    (valid : b.Valid G)
    {S T F V P Q : Finset α} (m : F ⊆ G)
    (a : CatWords S P T) (c : CatWords T Q F) (d : CatWords S Q V) (e : CatWords V P F)
    {D : N} {x : Mor D (b.v P ⊗ₒ D)} {y : Mor D (b.v Q ⊗ₒ D)}
    (h : commute x y) :
    plug x (b.mul S P T) ≫ₐ plug y (b.mul T Q F) =
      plug y (b.mul S Q V) ≫ₐ plug x (b.mul V P F) := by
  obtain ⟨i,u⟩ := deg_three (A := P) (B := Q) (C := S) (D := F) (by rw [← c.add,← a.add]; abel)
  rw [plug_series _ _ _ _ (valid.assoc a c i u.symm m),
    plug_series _ _ _ _ (valid.assoc d e i.symm u.symm m),
    series_comm h (valid.braid i (u.left.trans m))]

variable {α : Type} {b : Book N α}
variable {A : Vtx n → Finset α} {Y : Fin n → Finset α} {r : Mixer fun j => b.v (Y j)}

variable (b A r) in
lemma bolt_step {s t j} (h : Step s t j) :
    bolt b A r s t h.edge = plug (r.send j) (b.mul (A s) (Y j) (A t)) := by
  have e : j = h.edge.step.choose :=
    by_contradiction fun n => h.ne (h.edge.step.choose_spec.same j n)
  unfold bolt; rw [← e]

lemma bolt_local [DecidableEq α] {ρ x} (h : r.Runs ρ x) (k : ℕ)
    (valid : ∀ u, level u = k+2 → ∃ G, b.Valid G ∧ A u ⊆ G)
    (cat : ∀ {s t j}, Step s t j → k ≤ level s → CatWords (A s) (Y j) (A t)) :
    diff _ (bolt b A r) k ≫ₐ diff _ (bolt b A r) (k+1) = 0 := by
  apply sq_layer
  rintro s t u v _ _ _ _ hs ⟨i,j,ne,a,c,d,e⟩
  rw [bolt_step _ _ _ a,bolt_step _ _ _ c,bolt_step _ _ _ d,bolt_step _ _ _ e]
  obtain ⟨_,l,m⟩ := valid u (by rw [c.edge.level,a.edge.level,hs])
  exact wired_square l m (cat a hs.ge) (cat c (by rw [a.edge.level,hs]; omega))
    (cat d hs.ge) (cat e (by rw [d.edge.level,hs]; omega)) (h.comm ne)

end Fire
end OAI.NumberTheory.Langlands.LatticeModifications
