module
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.TriCat.TriAPI

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hop
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Echo

/-!
# Legs: maps between upper cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


namespace Leg

variable {C : TriCat.{0}} {P : Cuts C} {p : ℝ}
variable {A B X Y : C} {i : A ⟶ X} {j : B ⟶ Y}

lemma lift (h : Leg P p j) (ha : P.High p A) :
    Function.Bijective (fun f : A ⟶ B => f ≫ j) := by
  obtain ⟨_,_,t⟩ := C.cone j
  exact ⟨fun {_ _} => P.lift_ext t (P.low_mono (h.low t) (by linarith)) ha,
    P.lift t (h.low t) ha⟩

lemma unique {j : B ⟶ X} (h : Leg P p i) (k : Leg P p j)
    (m : A ⟶ B) (em : m ≫ j = i) : IsIso m := by
  obtain ⟨n, (en : _ ≫ _ = _)⟩ := (h.lift k.high).2 j
  exact ⟨n, (h.lift h.high).1 (by simp [en,em]),
    (k.lift k.high).1 (by simp [em,en])⟩

lemma of_tri {u : X ⟶ Y} (t : C.tri i u) (ha : P.High p A) (l : P.Low p Y) :
    Leg P p i := ⟨ha,fun {_ _} v => P.low_iso l (t.cone_iso v).choose⟩

lemma echo (h : Leg P p i) (e : Echo i j) : Leg P p j := by
  obtain ⟨a,b,w⟩ := e
  obtain ⟨_,u,t⟩ := C.cone i
  exact of_tri (u := b.inv ≫ u) (t.of_iso a b (.refl _) w (by simp))
    (P.high_iso h.high a) (h.low t)

variable {D : TriCat.{0}} {F : C ⥤ D}

lemma map (h : Leg P p i) {Q : Cuts D} (ex : TriCat.Exact F)
    (high : ∀ ⦃X⦄, P.High p X → Q.High p (F.obj X))
    (low : ∀ ⦃X⦄, P.Low p X → Q.Low p (F.obj X)) : Leg Q p (F.map i) := by
  obtain ⟨_,_,t⟩ := C.cone i
  exact of_tri (ex t) (high h.high) (low (h.low t))

lemma display {P : Price C} {Q : Price D} (h : Leg P.toCuts p i) (d : P.Display Q F) :
    Leg Q.toCuts p (F.map i) :=
  h.map d.exact (fun _ x => d.high x) (fun _ x => d.low x)

section

variable {price : ℕ → Cuts C} {θ : ℕ → ℝ}

def Expanding (price : ℕ → Cuts C) (θ : ℕ → ℝ) : Prop :=
  ∀ n X, (price n).High (θ n) X → (price (n+1)).High (θ (n+1)) X

variable {U V Y₁ Y₂ : ℕ ⥤ C} {u : U ⟶ Y₁} {v : V ⟶ Y₂}

theorem along (hu : ∀ n, Leg (price n) (θ n) (u.app n))
    (hv : ∀ n, Leg (price n) (θ n) (v.app n))
    (mono : Expanding price θ) (e : Y₁ ≅ Y₂) :
    ∃ i : U ≅ V, u ≫ e.hom = i.hom ≫ v := by
  choose m w using fun n =>
    ((hv n).lift (hu n).high).2 (u.app n ≫ e.hom.app n)
  change ∀ n, m n ≫ v.app n = _ at w
  have step n : U.map (stride n) ≫ m (n+1) = m n ≫ V.map (stride n) := by
    apply ((hv _).lift (mono n _ (hu n).high)).1
    dsimp only
    rw [Category.assoc,w,Category.assoc,v.naturality,← Category.assoc (m n),w]
    simp
  let f : U ⟶ V := NatTrans.ofSequence m step
  have inst n : IsIso (f.app n) := by
    exact ((hu n).echo (Echo.post (e.hom.app n)).symm).unique (hv n) _ (w n)
  have := NatIso.isIso_of_isIso_app f
  exact ⟨asIso f, by ext n; exact (w n).symm⟩

lemma single (P : Cuts C) (p : ℝ) (X : C) :
    ∃ (A : C) (i : A ⟶ X), Leg P p i := by
  obtain ⟨_,_,h,l,i,_,t⟩ := P.exists_cut p X
  exact ⟨_,i,of_tri t h l⟩

lemma chain (mono : Expanding price θ) (Y : ℕ ⥤ C) :
    ∃ (H : ℕ ⥤ C) (u : H ⟶ Y), ∀ n, Leg (price n) (θ n) (u.app n) := by
  choose A i h using fun n => single (price n) (θ n) (Y.obj n)
  choose f w using fun n =>
    ((h _).lift (mono n _ (h n).high)).2 (i n ≫ Y.map (stride n))
  exact ⟨Functor.ofSequence f,
    NatTrans.ofSequence i (fun n => by rw [Functor.ofSequence_map_homOfLE_succ]; exact w n), h⟩

end

end Leg

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
