module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.TriCat.Thick
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.Probe.StepsAPI
public import OAI.NumberTheory.Langlands.Price.Vertex.VertexDef

/-!
# Completeness on diagram categories

Pointwise criterion (seam), using bounds extended over generators.
The second seam LampAPI packages the Kronecker triangle, decomposition
and application of vertex prices needed for integral pricing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open _root_.CategoryTheory Filter Topology DG

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}

/-- If pointwise mass tends to zero then diagram mass tends to zero. -/
def Peaks {K : Shape} {A : DGCat.{0}} [Stable A]
    (P : Price (K ⤇ A).triCat) (Q : Price A.triCat) : Prop :=
  ∀ X : ℕ → Diag K A,
    (∀ v, Tendsto (fun n => Q.mass ((X n).ob v)) atTop (𝓝 0)) →
      Tendsto (fun n => P.mass (X n)) atTop (𝓝 0)

/-- Criterion by boundedness and detection (seam). -/
class DiagPeakAPI : Prop where
  complete {K : Shape} {A : DGCat.{0}} [Stable A]
    {P : Price (K ⤇ A).triCat} {Q : Price A.triCat} :
    Q.Complete → (∀ v, P.MapBounded Q (vert A v).h) → P.Peaks Q → P.Complete

/-- One triangle fee. -/
structure Blend (P : Price C) (X Y Z : C) : Prop where
  high {p} : P.High p X → P.High p Y → P.High (p-1) Z
  low {p} : P.Low p X → P.Low p Y → P.Low (p+1) Z
  mass : P.mass Z ≤ P.mass X + P.mass Y

namespace Blend

variable {X Y Z : C}

lemma ge {p} (h : P.Blend X Y Z) (x : P.Ge p X) (y : P.Ge p Y) : P.Ge (p-1) Z := by
  intro a ha
  simpa using h.high (x (a := a+1) (by linarith)) (y (by linarith))

lemma mid (t : C.ext X Z Y) : P.Blend X Y Z where
  high x y := P.high_mono (P.high_ext t x y) (by linarith)
  low x y := P.low_mono (P.low_ext t x y) (by linarith)
  mass := P.mass_triangle t

lemma right (t : C.ext X Y Z) : P.Blend X Y Z := by
  obtain ⟨_,s⟩ := C.exists_susp X
  exact {
    high x y := P.high_ext (t.rot s) (P.high_mono y (by linarith))
      (P.high_shift s x (by linarith))
    low x y := P.low_ext (t.rot s) (P.low_mono y (by linarith)) ((P.low_susp s).mpr x)
    mass := P.mass_triangle_right t
  }

lemma left (t : C.ext Z X Y) : P.Blend X Y Z := by
  obtain ⟨_,s⟩ := C.exists_loop Y
  exact {
    high x y := P.high_ext (t.rot' s) ((P.high_susp s).mp (by simpa)) (P.high_mono x (by linarith))
    low x y := P.low_ext (t.rot' s) (P.low_shift s y (by linarith)) (P.low_mono x (by linarith))
    mass := P.mass_triangle_left t
  }

end Blend

namespace Blend

lemma retract {X Y : C} (r : Retract X Y) : P.Blend Y Y X where
  high y _ := by
    apply P.high_of_orth
    intro W w f
    have z := P.orth (P.high_mono y (by linarith)) w (r.r ≫ f)
    simpa using congrArg (r.i ≫ ·) z
  low y _ := by
    apply P.low_of_orth
    intro W w f
    have z := P.orth w (P.low_mono y (by linarith)) (f ≫ r.i)
    simpa using congrArg (· ≫ r.r) z
  mass := (P.mass_le_of_retract r).trans (le_add_of_nonneg_right (P.mass_nonneg _))

end Blend

namespace MapBounded

variable {F G H : C ⥤ D}

lemma blend (f : P.MapBounded Q F) (g : P.MapBounded Q G)
    (t : ∀ X, Q.Blend (F.obj X) (G.obj X) (H.obj X)) : P.MapBounded Q H where
  phase := by
    obtain ⟨a,x⟩ := f.phase
    obtain ⟨b,y⟩ := g.phase
    have u := x.mono (le_max_left a b)
    have v := y.mono (le_max_right a b)
    exact ⟨max a b + 1,{
      ge _ _ h := by rw [← sub_sub]; exact (t _).ge (u.ge h) (v.ge h)
      low _ _ h := by rw [← add_assoc]; exact (t _).low (u.low h) (v.low h)
    }⟩
  mass := by
    obtain ⟨a,x⟩ := f.mass
    obtain ⟨b,y⟩ := g.mass
    exact ⟨a+b, fun X => by rw [add_mul]; exact (t X).mass.trans (add_le_add (x _) (y _))⟩

open Limits

lemma point_zero (h : ∀ X, IsZero (F.obj X)) : P.MapBounded Q F where
  phase := ⟨0, fun _ X _ _ _ => Q.high_zero _ (h X), fun _ X _ => Q.low_zero _ (h X)⟩
  mass := ⟨0, fun X => by rw [zero_mul, Q.mass_of_isZero (h X)]⟩

lemma thick {T : TriCat.{0}} (F : T → (C ⥤ D))
    (run : C → (T ⥤ D)) (agree : ∀ X i, (F i).obj X = (run X).obj i)
    (ex : ∀ X, TriCat.Exact (run X)) : T.Thick (fun i => P.MapBounded Q (F i)) where
  zero := point_zero (by intro X; rw [agree]; exact (ex X).isZero (isZero_zero _))
  left t f g := f.blend g (fun X => by rw [agree,agree,agree]; exact .left (t.map (ex X)))
  mid t f g := f.blend g (fun X => by rw [agree,agree,agree]; exact .mid (t.map (ex X)))
  right t f g := f.blend g (fun X => by rw [agree,agree,agree]; exact .right (t.map (ex X)))
  retract r f := f.blend f (fun X => by rw [agree,agree]; exact .retract (r.map (run X)))

end MapBounded

variable [DiagPeakAPI] {A T : DGCat.{0}} [Stable A] [Stable T] {Q : Price A.triCat}

/-- Completeness tested on generators (for pencils). -/
lemma Peaks.enh {P : Price (T ⇉ A).triCat} (h : P.Peaks Q) (q : Q.Complete)
    {ι : Type*} (s : ι → T.Obj)
    (gen : ∀ p, T.triCat.Thick p → (∀ i, p (s i)) → ∀ X, p X)
    (b : ∀ i, P.MapBounded Q (vert A (s i)).h) : P.Complete := by
  refine DiagPeakAPI.complete q (gen _ ?_ b) h
  exact MapBounded.thick _ (fun X => X.h) (fun _ _ => rfl) (fun X => X.exact)

open Probe

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {d : ι → ℕ}

/-- Completeness tested on corners. -/
lemma Peaks.probe {P : Price (cat G d A).triCat} (h : P.Peaks Q) (q : Q.Complete)
    (b : ∀ x, P.MapBounded Q (eval G d A x)) : P.Complete := by
  refine DiagPeakAPI.complete q ?_ h
  suffices t : (cpx (Line G d)).triCat.Thick (fun i => P.MapBounded Q (vert A i).h) from
    tw.ι_gen _ t.toStable (by rintro ⟨⟨x⟩⟩; exact b x)
  exact MapBounded.thick _ (spec G d).read (fun _ _ => rfl)
    (fun X => ((spec G d).under X).exact)

end OAI.NumberTheory.Langlands.Price

namespace OAI.NumberTheory.Langlands.Price

open _root_.CategoryTheory Filter Topology DG

lemma Peaks.finite {K : Shape} {A : DGCat.{0}} [Stable A]
    {P : Price (K ⤇ A).triCat} {Q : Price A.triCat} {ι : Type} [Finite ι]
    (f : ι → K.Obj) (c : ℝ)
    (recovers : ∀ X : Diag K A, ∀ e : ℝ, 0 ≤ e → (∀ i, Q.mass (X.ob (f i)) ≤ e) →
      P.mass X ≤ c * e) : P.Peaks Q := by
  intro X z
  let := Fintype.ofFinite ι
  have t := (tendsto_finsetSum Finset.univ (fun i _ => z (f i))).const_mul c
  simp only [Finset.sum_const_zero,mul_zero] at t
  refine squeeze_zero (fun n => P.mass_nonneg _) (fun n => recovers _ _ ?_ ?_) t
  · exact Finset.sum_nonneg fun _ _ => Q.mass_nonneg _
  · exact fun i => Finset.single_le_sum (f := fun j => Q.mass ((X n).ob (f j)))
      (fun _ _ => Q.mass_nonneg _) (Finset.mem_univ i)

end OAI.NumberTheory.Langlands.Price

/-!
# Abstract Kronecker data (lamp)
-/

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Limits

/-- Two entries. -/
abbrev duo {α : Sort*} (x y : α) (i : Bool) : α := cond i y x

variable {C D : TriCat.{0}}

structure Lamp (F : ℤ → C ⥤ D) : Prop where
  exact (j) : TriCat.Exact (F j)
  triangle (X j) :
    D.ext ((F j).obj X) ((F (j+1)).obj X ⊞ (F (j+1)).obj X) ((F (j+2)).obj X)
  blink (X j) :
    ∃ A B : C, C.ext A X B ∧ IsZero ((F j).obj A) ∧ IsZero ((F (j+1)).obj B)
  vertex (j) {P : Price D} (pc : P.Complete) (k α : Bool → ℝ)
    (pos : ∀ i, 0 < k i) (range : α false - α true ∈ Set.Ico 0 1) :
    ∃ V : Price C, V.Vertex (D := fun _ => D) (fun _ => P) (duo (F j) (F (j+1)))
      k α (α true) (α false)

open DG

class LampAPI : Prop where
  lamp (A : DGCat.{0}) [Stable A] :
    Lamp (C := (cat ℤ (one 1) A).triCat) (D := A.triCat) (fun j => see (pt j))

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Price.MapBounded

open _root_.CategoryTheory Limits

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D}

private def twin (F : C ⥤ D) : C ⥤ D where
  obj X := F.obj X ⊞ F.obj X
  map f := biprod.map (F.map f) (F.map f)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

lemma propagate_integer {F : ℤ → C ⥤ D}
    (t : ∀ X j, D.ext ((F j).obj X) ((F (j+1)).obj X ⊞ (F (j+1)).obj X) ((F (j+2)).obj X))
    (j : ℤ) (x : P.MapBounded Q (F j)) (y : P.MapBounded Q (F (j+1))) (n : ℤ) :
    P.MapBounded Q (F n) := by
  have two {G} (g : P.MapBounded Q G) : P.MapBounded Q (twin G) :=
    g.blend g (fun _ => .mid (D.biprod_tri ..).ext)
  suffices P.MapBounded Q (F n) ∧ P.MapBounded Q (F (n+1)) from this.1
  induction n using Int.inductionOn' (b := j) with
  | zero => exact ⟨x,y⟩
  | succ n _ h =>
    rw [show n+1+1 = n+2 by omega]
    exact ⟨h.2,h.1.blend (two h.2) (fun _ => .right (t _ _))⟩
  | pred n _ h =>
    rw [sub_add_cancel]
    refine ⟨(two h.1).blend h.2 (fun X => .left ?_),h.1⟩
    have k := t X (n-1)
    rw [sub_add_cancel, show n-1+2=n+1 by omega] at k
    exact k

end OAI.NumberTheory.Langlands.Price.MapBounded
