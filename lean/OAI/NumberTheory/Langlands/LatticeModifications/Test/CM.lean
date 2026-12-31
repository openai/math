module

public import OAI.NumberTheory.Langlands.DG.Pass
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Positive
import OAI.NumberTheory.Langlands.TriCat.ThickOrth
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Read
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.Exact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


/-!
# CM criterion

Vanishing criterion by solving column cycles in a packet domain. We
use a "certificate" predicate on targets, for example checking acyclicity
in a fixed degree for sufficiently many evaluations.
-/

namespace Test

open cpx

variable {ι : Type} (S : Test ι) (p : S.Packet → Prop)

/-- Certificate conditions. -/
structure IsCert (c : S.Tw.Obj → ℤ → Prop) : Prop where
  shift {X k} (n : ℤ) : c X (k-n) → c (tw.sh X n) k
  move {X Y} {k : ℤ} (f : X ⟶ Y) :
    c X k → Cover Y p → IsIso (S.q.h.map f) → c Y k

/-- Column criterion for clearing maps out of the packet a. -/
def ClearsColumns (c : S.Tw.Obj → ℤ → Prop) (a : S.Packet) : Prop :=
  ∀ X : S.Tw.Obj, Cover X p → c X 0 →
    ∀ f (h : Cycle X 0 a f), S.q.h.map h.cls = 0

variable {S p}

theorem isCert_forall {I : Sort*} {c : I → S.Tw.Obj → ℤ → Prop}
    (h : ∀ i, S.IsCert p (c i)) :
    S.IsCert p (fun X k => ∀ i, c i X k) where
  shift n x i := (h i).shift n (x i)
  move f x y u i := (h i).move f (x i) y u

open Filter

variable {D : Type*} [Category.{0} D] [Preadditive D] [Linear ℚ D]

variable {I : Type*} (R : I → S.Reading D) (l : Filter I)

/-- The eventual readings certificate. -/
theorem isCert_eventually_reads [RoofLaw]
    (v : ∀ᶠ i in l, (R i).Valid)
    (d : ∀ a, p a → ∀ᶠ i in l, (R i).dom a) :
    S.IsCert p (fun X k => ∀ᶠ i in l, (R i).reads X k) where
  shift n x := x.mono (fun i => ((R i).reads_shift n).mpr)
  move {X Y} _ f x y u := by
    have b : ∀ᶠ i in l, Cover Y (R i).dom :=
      eventually_all.mpr (fun j => d _ (y j))
    filter_upwards [v,x,b] with i vi xi bi
    exact (vi.reads_iff_of_unit ((R i).cover xi) bi f u).mp xi

private theorem cancelTwo {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A X Y Z : C} {f : A ⟶ X} {t : X ⟶ Y} {s : Y ⟶ Z}
    (u : IsIso t) (v : IsIso s) (w : (f ≫ t) ≫ s = 0) : f = 0 := by
  rwa [← cancel_mono t,← cancel_mono s,zero_comp,zero_comp]

variable [RoofLaw] {c : S.Tw.Obj → ℤ → Prop} {a : S.Packet}

theorem ClearsColumns.eq_zero (sol : S.ClearsColumns p c a)
    (hc : S.IsCert p c) (r : S.ResolvesOn p)
    {X} (x : c X 0) (f : S.gen.obj a ⟶ S.q.ob X) : f = 0 := by
  change S.q.h.obj ((spot S.Packet 0).obj a) ⟶ S.q.h.obj X at f
  obtain ⟨Y,t,g,u,e⟩ := S.verdier.cospan f
  obtain ⟨Z,z,s,v⟩ := r Y
  have cz := hc.move (t ≫ s) x z (by rw [Functor.map_comp]; infer_instance)
  obtain ⟨b,h,hb⟩ := exists_cycle (g ≫ s)
  have w := sol Z z cz b h
  rw [hb,Functor.map_comp,← e] at w
  exact cancelTwo u v w

/-- Certified effaceability at layer -n implies vanishing to the
target shifted by n, in the tester. -/
theorem ClearsColumns.vanish (sol : S.ClearsColumns p c a)
    (hc : S.IsCert p c) (r : S.ResolvesOn p)
    {X n} (x : c X (-n)) :
    Subsingleton (S.gen.obj a ⟶ S.T.triCat.shift (S.q.ob X) n) := by
  have y : c (tw.sh X n) 0 := hc.shift n (by simpa)
  let e : S.q.ob (tw.sh X n) ≅ S.T.triCat.shift (S.q.ob X) n :=
    S.q.h.mapIso (tw.shift X n).tri_iso.some ≪≫ (S.q.exact.shift X n).some
  constructor
  intro f g
  rw [← cancel_mono e.inv, sol.eq_zero hc r y (f ≫ e.inv),sol.eq_zero hc r y (g ≫ e.inv)]

end Test
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


namespace Test

open cpx

variable {ι : Type} (S : Test ι)

theorem eq_zero_of_pass [MoritaLaw] {X : S.Tw.Obj} {a f} (h : Cycle X 0 a f)
    (p : Pass (fun f => IsIso (S.gen.map f)) X a f) :
    S.q.h.map h.cls = 0 :=
  p.eq_zero h S.q (fun _ hf => hf)

private theorem self {C : TriCat} {X : C} (h : ∀ n, Subsingleton (X ⟶ C.shift X n)) :
    IsZero X := by
  have z := h 0
  rw [C.shift_zero] at z
  exact IsZero.iff_id_eq_zero _ |>.mpr (Subsingleton.elim ..)

theorem null_of_orth [RoofLaw] {X}
    (h : ∀ a n, Subsingleton (S.gen.obj a ⟶ S.T.triCat.shift (S.q.ob X) n)) :
    S.null X :=
  S.null_iff.mpr (self (C := S.T.triCat) (X := S.q.ob X) (S.generates
    (TriCat.thick_orth_target (C := S.T.triCat) (S.q.ob X)).toStable h (S.q.ob X)))

end Test
end OAI.NumberTheory.Langlands.LatticeModifications
