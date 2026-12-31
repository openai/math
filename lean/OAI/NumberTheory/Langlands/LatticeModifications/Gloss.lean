module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
public import OAI.NumberTheory.Langlands.LatticeModifications.Rune
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Adding derivatives in old directions

Lets interoperability of script issuance (at zero) handle all
coefficients of the horizontal restricted answer polynomial.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab

namespace Desk
variable {P Q : Desk} {s : P.Script} (l : List (P.ι → ℝ))

def scaleGloss (P : Desk) (l : List (P.ι → ℝ)) (s : P.Script) : P.Script :=
  s.map fun r => (r.1, rune l * r.2)

lemma of_scaleGloss {d a} (h : (d,a) ∈ P.scaleGloss l s) :
    ∃ b, (d,b) ∈ s ∧ a = rune l * b := by
  obtain ⟨⟨d,b⟩,e,k⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
  exact ⟨_,e,rfl⟩

lemma Sound.scaleGloss (h : P.Sound s) : P.Sound (P.scaleGloss l s) where
  cover := by simp only [Desk.scaleGloss,List.map_map]; exact h.cover
  overlap ed ee := by
    obtain ⟨_,e,rfl⟩ := of_scaleGloss l ed
    obtain ⟨_,f,rfl⟩ := of_scaleGloss l ee
    rw [← mul_sub]
    exact .mul (h.overlap e f) _

lemma Blend.scaleGloss {t w z} (h : P.Blend s t z w) :
    P.Blend (P.scaleGloss l s) (P.scaleGloss l t) z (P.scaleGloss l w) := by
  intro _ _ _ _ _ _ i j k
  obtain ⟨_,e,rfl⟩ := of_scaleGloss l i
  obtain ⟨_,f,rfl⟩ := of_scaleGloss l j
  obtain ⟨_,g,rfl⟩ := of_scaleGloss l k
  simpa only [mul_sub,mul_add,mul_smul_comm] using (h e f g).mul (rune l)

lemma scaleGloss_whole (a) : P.scaleGloss l (P.whole a) = P.whole (rune l * a) := rfl

lemma Cong.scaleGloss {t} (h : P.Cong s t) : P.Cong (P.scaleGloss l s) (P.scaleGloss l t) :=
  let ⟨_,e,f⟩ := h
  ⟨_, P.vertical.mul_mem_left _ e, f.scaleGloss l⟩

lemma Budget.scaleGloss {j c pay r F dep} (h : P.Budget s j c pay r F dep)
    {F'} (e : F ⊆ F') (f : ∀ x ∈ l, x ∈ F') :
    P.Budget (P.scaleGloss l s) (j+l.length) c pay r F' dep := by
  induction h generalizing F' with
  | leaf cost eq =>
    refine .leaf (cost.rune_mul l e f) ?_
    intro _ _ x
    obtain ⟨_,k,rfl⟩ := of_scaleGloss l x
    rw [← mul_sub]
    exact (eq k).mul _
  | cover d _ _ i k => exact .cover d (i e f) (k e f)
  | spend d _ _ i k =>
    exact .spend d (i e f)
      (k (Set.insert_subset_insert e) (fun x hx => Set.mem_insert_of_mem _ (f x hx)))


lemma Hom.rune' (f : P.Hom Q) :
    f.poly (rune l) = rune (l.map f.route.vec) := by
  induction l with
  | nil => simp [rune]
  | cons x l i =>
    change f.poly (P.deriv x * rune l) = Q.deriv (f.route.vec x) * rune _
    rw [map_mul,f.poly_deriv,i]

lemma Hom.scaleGloss (f : P.Hom Q) :
    f.script (P.scaleGloss l s) = Q.scaleGloss (l.map f.route.vec) (f.script s) := by
  simp [Hom.script,Desk.scaleGloss,Function.comp_def,f.rune']

lemma Reads.scaleGloss {D : TriCat} {S χ q} (h : P.Reads D S χ s q) :
    P.Reads D S χ (P.scaleGloss l s) (fun X => Euler.diff (rune l) (q X)) where
  add := by
    intro _ _ _ x y z e
    beta_reduce
    rw [h.add x y z e,map_add]
  piece p X x := by
    obtain ⟨_,k,rfl⟩ := of_scaleGloss l p
    rw [h.piece k X x, Euler.diff_mul]

end Desk

namespace Direction
variable {σ : Type} {L : Lab σ} {d : Direction L} {s : d.desk.Script}

theorem Cheap.scaleGloss {t r y} (h : d.Cheap s t r y)
    (l) (f : ∀ x ∈ l, d.cone.Fits (r • x) y) :
    d.Cheap (d.desk.scaleGloss l s) {t with j := t.j+l.length} r y :=
  let ⟨_,F,g,e,i⟩ := h.budget
  ⟨h.sound.scaleGloss l,h.pos,h.nn,
    _,F ∪ {x| x ∈ l},g.scaleGloss l Set.subset_union_left (fun _ k => .inr k),
    fun x z => z.elim (e x) (f x), i⟩


theorem Eligible.scaleGloss (h : d.Eligible s) (v : d.Valid)
    (l : List (σ → ℝ)) :
    d.Eligible (d.desk.scaleGloss (l.map d.old.vec) s) := by
  obtain ⟨_,r,y,_,c⟩ := h
  obtain ⟨k,hk,f⟩ := compact_fits
    (y::(l.map (r • ·))).finite_toSet.isCompact
    (isCompact_singleton (x := L.unit)) (L := L)
    (by simpa using L.unit_pos)
  have g := c.mono (v.safe.le (f _ (.head _) _ rfl).le)
  apply (g.scaleGloss _ _).eligible (L.unit_pos.smul hk).nn
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  rw [← map_smul]
  exact v.safe.fits (f _ (.tail _ (List.mem_map_of_mem hz)) _ rfl)

end Direction

theorem Register.Valid.scaleGloss {σ : Type} {L : Lab σ} {d : Direction L}
    {R : Register d} {n T} (h : R.Valid n T) {s} (e : d.desk.Sound s) (l) (X) :
    R.read (d.desk.scaleGloss l s) X = Euler.diff (rune l) (R.read s X) :=
  h.laws.unique (e.scaleGloss l) (h.reads (e.scaleGloss l)) ((h.reads e).scaleGloss l) _ (h.top X)

end OAI.NumberTheory.Langlands.LatticeModifications

