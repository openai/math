module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookCut
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Variation of supported readings through Books

A narrow object of a Book, killed by a traced mark that translates by
small displacement, can be represented with componentwise square-kill.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits _root_.Filter DG Lab


namespace Mark

section
variable {C : DGCat.{0}} (m : Mark C) {X Y Z : C.Obj}

/-- The section iterated twice vanishes. -/
@[expose] def Nil (X : C.Obj) : Prop :=
  m.arrow X ≫ m.arrow (m.obj X) = 0

variable [Stable C] (p : Price C.triCat)

theorem retain (s : p.Strict p m.h 1) {a} (t : p.IsCut a X Y Z)
    (h : m.arrow Y = 0) : m.arrow X = 0 ∧ m.arrow Z = 0 := by
  obtain ⟨i,j,r⟩ := t.ext
  exact ⟨p.lift_ext (m.exact r) (s.low t.low) t.high (by
    rw [← m.naturality,h,comp_zero,zero_comp]),
    p.desc_ext r t.high (s.low t.low) (by rw [m.naturality,h,zero_comp,comp_zero])⟩

theorem retain_nil (s : p.Strict p m.h (1/2)) (a) (h : m.Nil Y) :
    m.Nil (p.upper a Y) := by
  have t := p.cut a Y
  obtain ⟨i,_,r⟩ := t.ext
  refine p.lift_ext (m.exact (m.exact r)) (p.low_mono (s.low (s.low t.low)) (by linarith))
    t.high ?_
  rw [Category.assoc, ← m.naturality, ← Category.assoc, ← m.naturality,
    Category.assoc,h,comp_zero,zero_comp]

end

private theorem cone_zero {C : TriCat} {X X' Y Y' Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : C.susp X X') (e : Y ≅ Y')
    (t : C.tri f g) (h : f ≫ e.hom = 0) : C.ext X' Z Y' := by
  have hz : f = 0 := (cancel_mono e.hom).mp (h.trans (zero_comp ..).symm)
  obtain ⟨_,_,r,_⟩ := s.tri.oct (C.id₂ Y) (j := g) (by rw [hz] at t; simpa)
  exact r.ext.of_iso (.refl _) (.refl _) e

private theorem cone_nil {C : DGCat.{0}} [Stable C] {m : Mark C} {X Y Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (s : m.Self)
    (t : C.triCat.tri f g) {e : Y ≅ m.obj X} (h : f ≫ e.hom = m.arrow X) :
    m.Nil Z :=
  s.square (g := e.inv ≫ g) (t.of_iso (.refl _) e (.refl _) (by simpa))
 
variable {I ι : Type} {U : UFrame I} {L : Lab ι} {B : Catalog U L}
  {P : Press B.C} {n : ∀ i, Mark (B.C i)} {d : ℕ}

/-- Can be represented with componentwise double kill. -/
@[expose] def RepNil {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    (K : BUP U C) (n : ∀ i, Mark (C i)) (X : K.cat.Obj) : Prop :=
  ∃ x : K.pre.Obj, Nonempty (X ≅ K.ob x) ∧ ∀ᶠ i in U.f, (n i).Nil (x.1 i)

variable [BookLaw] [Price.InitialAPI] (h : B.InPrint d P)
    {m : Mark (B.print P).C} {v : ι → ℝ} {X : (B.print P).C.Obj}

include h in
theorem Trace.repNil (t : Trace (B.K P) n m) (r : Runs B n v)
    (self : ∀ᶠ i in U.f, (n i).Self)
    {z} (hz : z ∈ L.tube) {δ : ℝ} (hδ : 0 < δ) (cost : 4*d*δ ≤ 1/2)
    (fits : L.Fits v (δ • Lab.im z))
    {a b} (x : ((B.print P).P.price z).Ioc a b X) (ab : b < a + 1/2)
    (kill : m.arrow X = 0) :
    RepNil (B.K P) n X := by
  let := h.valid.pre_stable
  let C := (B.print P).C
  let p := (B.print P).P.price z
  obtain ⟨D,sD⟩ := C.triCat.exists_loop X
  obtain ⟨u,⟨i⟩⟩ := h.valid.exists_rep D
  have s := sD.of_iso i.symm (.refl _)
  obtain ⟨y,f,⟨j,e⟩,e'⟩ := t u
  obtain ⟨w,g,g0⟩ := (B.K P).pre.triCat.cone f
  have ext := cone_zero s j ((B.K P).q.exact g0) (e.trans ((m.zero_susp s).mpr kill))

  have low : p.Low (b-1) ((B.K P).ob u) :=
    (p.low_susp s).mp (by simpa using x.2)
  have low' := (((t.translates h r).strict h.bench hz hδ fits).mono cost).low low

  obtain ⟨z',lift,bk,iso⟩ := h.realize_upper hz w (by linarith) ext x.1 low'
  refine ⟨_,iso,?_⟩
  filter_upwards [e',self,h.stock.lot,r,lift] with i ⟨j,k⟩ si l ri li
  have f' := l.safe.fits fits
  rw [map_smul] at f'
  have st := ri.strict l.bench li.1 hδ
    (f'.mono (((l.safe.le_im z).trans li.2).smul hδ.le))
  exact (n i).retain_nil _ (st.mono cost) _
    (cone_nil si (((B.K P).eval i).exact g0) k)

/-- Reduction to representatives with double section killed.
Typical predicate: equality of two additive charges. -/
theorem Trace.induction (h : B.InPrint d P) (t : Trace (B.K P) n m) (r : Runs B n v)
    (self : ∀ᶠ i in U.f, (n i).Self)
    (R : (B.print P).C.Obj → Prop)
    (step : ∀ Y X Z, (B.print P).C.triCat.ext Y X Z → m.arrow Y = 0 →
      m.arrow X = 0 → m.arrow Z = 0 → R Y → R Z → R X)
    (base : ∀ X, RepNil (B.K P) n X → m.arrow X = 0 → R X) :
    m.arrow X = 0 → R X := by
  let δ := 1 / (8 * (d:ℝ) + 1)
  have d0 : 0 < δ := by unfold δ; positivity
  have cost : 4*d*δ ≤ 1/2 := by unfold δ; field_simp; linarith
  obtain ⟨k,k0,f⟩ := L.unit_pos.exists_fits v
  let z := ic ((k/δ) • L.unit)
  have hz : z ∈ L.tube := by simpa [z, mem_tube] using L.unit_pos.smul (div_pos k0 d0)
  have fits : L.Fits v (δ • Lab.im z) := by simpa [z, smul_smul, show δ * (k/δ) = k by field_simp] using f
  refine ((B.print P).P.price z).induction (R := fun X => m.arrow X = 0 → R X)
    (show 0 < (1/4 : ℝ) by norm_num)
    (fun _ _ _ _ e x k => base _ (t.repNil h r self hz d0 cost fits x (by linarith) k) k) ?_ X
  intro _ _ _ _ c a b u
  have j := m.retain _ (((t.translates h r).strict h.bench hz d0 fits).mono (by linarith)) c u
  exact step _ _ _ c.ext j.1 u j.2 (a j.1) (b j.2)


end Mark
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
