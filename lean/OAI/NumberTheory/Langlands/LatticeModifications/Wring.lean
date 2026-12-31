module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drench
import OAI.NumberTheory.Langlands.AG.Equiv

/-! Reindexing digit charts. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}

open Depth


namespace Wring

open Langlands





abbrev head (x : Teich.Index n E (l+(u-t)) → A)
    (i : Teich.Index n E l) : A :=
  x (i.1,i.2.1,i.2.2.1,⟨_,lt_of_lt_of_le i.2.2.2.isLt (Nat.le_add_right ..)⟩)

lemma valid (x : Teich.Index n E (l+(u-t)) → A) (hl : 0 < l) :
    Teich.Valid (head x) ↔ Teich.Valid x := by
  have h : Teich.matrix (head x) = Teich.matrix x := by
    funext i
    unfold Teich.matrix
    simp only [Teich.pad,dite_eq_left hl,dite_eq_left (show 0 < l+(u-t) by omega)]
  simp only [Teich.Valid,h]

def front (t u : ℕ) (hl : 0 < l) : teich p k n E (l+(u-t)) ⟶ teich p k n E l :=
  Hom.perfection p
  { app x := ⟨((), head x.val.2), (valid _ hl).mpr x.property⟩
    naturality _ _ := rfl }

def tail (x : Teich.Index n E (l+(u-t)) → A) :
    Teich.Index n E u → A
  | (r,i,j,d) => if h : d.val < t then 0 else x (r,i,j,⟨l+(d.val-t),by omega⟩)


def back (l u : ℕ) (ht : 0 < t) : teich p k n E (l+(u-t)) ⟶ teich p k n E u :=
  Hom.perfection p
  { app {A} x := ⟨((), tail x.val.2), fun i => by
      convert isUnit_one (M := Matrix (Fin n) (Fin n) A)
      ext j k
      by_cases e : 0 < u <;> simp [Teich.matrix,Teich.pad,e,tail,ht]⟩
    naturality φ x := Subtype.ext (Prod.ext rfl (funext fun ⟨r,i,j,d⟩ => by
      change tail (φ ∘ x.val.2) (r,i,j,d) = φ (tail x.val.2 (r,i,j,d))
      simp only [tail]
      split
      · exact (map_zero φ.hom).symm
      · rfl)) }

def Blank (t : ℕ) (y : teich p k n E u A) : Prop :=
  ∀ r i j (d : Fin u), d.val < t → teich.vector y (r,i,j,d) = 0

variable (hl : 0 < l) (ht : 0 < t)

lemma blank (x : teich p k n E (l+(u-t)) A) : Blank t ((back l u ht).app x) := by
  intro r i j d h
  change tail (teich.vector x) (r,i,j,d) = _
  simp [tail,h]

variable (t) in
private def join (x : Teich.Index n E l → A) (y : Teich.Index n E u → A) :
    Teich.Index n E (l+(u-t)) → A
  | (r,i,j,d) => if h : d.val < l then x (r,i,j,⟨_,h⟩) else y (r,i,j,⟨d.val-l+t,by omega⟩)


private lemma recover (x : teich p k n E (l+(u-t)) A) :
    join t (teich.vector ((front t u hl).app x))
      (teich.vector ((back l u ht).app x)) = teich.vector x := by
  change join t (head (teich.vector x)) (tail (teich.vector x)) = _
  funext ⟨r,i,j,d⟩
  simp only [join]
  split
  · rfl
  · simp only [tail]
    split
    · omega
    · congr 5; omega
lemma wet (x : teich p k n E (l+(u-t)) A) (b : A) :
    Wet b x ↔ Wet b ((front t u hl).app x) ∧ Wet b ((back l u ht).app x) := by
  constructor
  · intro h
    constructor
    · exact fun _ => h _
    · rintro ⟨r,i,j,d⟩
      change _ ∣ tail (teich.vector x) (r,i,j,d)
      rw [tail]; split
      · exact dvd_zero _
      · apply h
  · rintro ⟨g,h⟩ ⟨r,i,j,d⟩
    rw [← recover hl ht,join]; split
    · apply g
    · apply h

variable [PerfectRing A p]

lemma vector_inj : Function.Injective (teich.vector (A := A) (p := p) (n := n) (E := E) (l := l)) :=
  fun _ _ h => (PerfectEquiv.proj ..).injective (Subtype.ext (Prod.ext rfl h))

lemma split_inj {x y : teich p k n E (l+(u-t)) A}
    (h : (front t u hl).app x = (front t u hl).app y)
    (h' : (back l u ht).app x = (back l u ht).app y) : x = y :=
  vector_inj (by rw [← recover hl ht x, ← recover hl ht y,h,h'])

lemma split_surj (x : teich p k n E l A) (y : teich p k n E u A) (hy : Blank t y) :
    ∃ z, (front t u hl).app z = x ∧ (back l u ht).app z = y := by
  let v := join t (teich.vector x) (teich.vector y)
  have e : head v = teich.vector x := by
    funext ⟨r,i,j,d⟩
    simp [head,v,join]
  have g : Teich.Valid v := by
    rw [← valid _ hl,e]
    exact ((perfection.proj ..).app x).property
  obtain ⟨z,hz⟩ := (PerfectEquiv.proj p (Teich.basic k n E (l+(u-t))) A).surjective ⟨((),v),g⟩
  have w : teich.vector z = v := congrArg (fun x => x.val.2) hz
  refine ⟨z,vector_inj ((congrArg head w).trans e),
    vector_inj ((congrArg tail w).trans ?_)⟩
  funext ⟨r,i,j,d⟩
  simp only [tail,v,join]
  split
  · exact (hy _ _ _ _ ‹_›).symm
  · split
    · omega
    · congr 5; omega

omit [PerfectRing A p] in
lemma front_zero : teich.origin p k n E _ ≫ front t u hl = teich.origin .. := by
  refine Space.hom_ext fun B _ => ?_
  refine ((teich.origin .. ≫ front t u hl).naturality (fromBase B) ()).trans
    (Eq.trans ?_ ((teich.origin ..).naturality (fromBase B) ()).symm)
  exact congrArg _ (vector_inj rfl)

variable [Finite E]

lemma blank_low (e : t ≤ u) (x : teich p k n E u A) :
    shot t (float x) = shot t 1 ↔ Blank t x := by
  rw [float, ← map_one (Gauge.map (n := n) (E := E) (Laurent.of (R := A) (p := p))),
     shot_witt,shot_witt,truncate]
  simp only [digits,Nat.cast_lt]
  have z (r : E) (i j) (d) :
      ((((1 : Gauge n E (WittVector p A)) r).val - 1) i j).digit d = 0 := by simp
  simp only [z]
  constructor
  · intro h r i j d hd
    simpa [Teich.pad] using h r i j _ hd
  · intro h r i j d hd
    rw [Teich.pad,dite_eq_left (lt_of_lt_of_le hd e)]
    exact h _ _ _ _ hd

end Wring
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
