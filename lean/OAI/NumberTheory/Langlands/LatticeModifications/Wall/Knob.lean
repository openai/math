module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Teich
import OAI.NumberTheory.Langlands.LatticeModifications.TeichIso

/-!
# Splitting off the low closing digits

Knob: Teich increments, valid.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Roster
variable (R : Roster)
abbrev Dial (m : ℕ) := R.I × Teich.Index R.n R.E m

def knobSub (m : ℕ) : Subsp (R.meadow (R.Dial m)) where
  mem z := ∀ i, Teich.Valid (fun j => z (i,j))
  map φ _ h i := (h i).map (core.map R.p φ).hom.toRingHom

abbrev knob (m : ℕ) := (R.knobSub m).space

abbrev dial (m : ℕ) := (R.knobSub m).ι

def still (m : ℕ) : pt R.k ⟶ R.knob m where
  app _ := ⟨fun _ => 0,fun _ => Teich.valid_zero⟩
  naturality φ _ := Subtype.ext (funext fun _ => (map_zero (core.map R.p φ).hom).symm)
end Roster


namespace Shape

open Langlands

variable {R : Roster} (S : Shape R) {m l : ℕ} {A : R.Alg}


def thread (h : m ≤ l) : R.Dial m → S.Wing l
  | (i,e,j,k,d) => S.windDigit i e j k (d.castLE h)

set_option backward.isDefEq.respectTransparency.types false in
lemma thread_inj (h : m ≤ l) : Function.Injective (S.thread h) := by
  rintro ⟨i,e,j,k,d⟩ ⟨i',e',j',k',d'⟩
  simp [thread,windDigit]
  exact fun a b c d e => ⟨a,b,c,d,e⟩

variable [NeZero m] [NeZero l]
open Increment

lemma legal (h : m ≤ l) (v : S.Wing l → R.Coord A) :
    Good (pad v) ↔ (∀ b e, IsUnit (1 + low (pad v) (.inl b) e)) ∧
    (R.knobSub m).mem (v ∘ S.thread h) := by
  have H (i e) : Teich.matrix (fun j => v (S.thread h (i,j))) e =
      1 + low (pad v) (.inr i) e := by
    unfold Teich.matrix
    congr 1
    apply Matrix.ext; intro j k
    rw [Matrix.of_apply,Teich.pad,dite_eq_left (NeZero.pos _)]
    unfold low
    rw [Matrix.of_apply,pad,dite_eq_right (fun t => t.1)]
    rfl
  rw [good_iff]
  constructor
  · exact fun g => ⟨fun b => g _,fun i e => (H i e).symm ▸ g (.inr i) e⟩
  · rintro ⟨g,a⟩ (b|i)
    · exact g _
    · exact fun e => H i e ▸ a i e

def touch (h : m ≤ l) : S.loft l ⟶ R.knob m where
  app v := ⟨_,((S.legal h _).mp v.2).2⟩
  naturality _ _ := rfl

variable {S}

/-- The full truncated-polynomial lift this control contributes, as closing increment. -/
def tune (d : R.knob m A) : Pilot R A :=
  fun i => Teich.gauge R.p (d.2 i)

omit [NeZero m] in
lemma tune_digit (d : R.knob m A) (i e j k n) :
    (Rema (tune d i) e j k).digit n =
    if hn : n < m then d.1 (i,e,j,k,⟨n,hn⟩) else 0 :=
  Teich.value_digit ..

omit [NeZero m] in
lemma map_tune {B : R.Alg} (f : A ⟶ B) (d : R.knob m A) :
    tune ((R.knob m).map f d) = Pilot.map f (tune d) :=
  funext fun i => Teich.gauge_map R.p (d.2 i) (core.map R.p f).hom.toRingHom

omit [NeZero m] in
lemma tune_still : tune ((R.still m).app (A:=A) ()) = 1 :=
  funext fun _ => Teich.gauge_zero R.p

lemma tune_touch (h : m ≤ l) (v : S.loft l A) :
    tune ((S.touch h).app v) = gust m v := by
  funext i
  apply Gauge.matrix_injective
  apply sub_left_injective (b := 1)
  change Rema _ = Rema _
  refine funext fun e => Matrix.ext fun j k => WittVector.ext_digit fun n => ?_
  rw [tune_digit,gust_digit m h]
  rfl

lemma touch_iff (h : m ≤ l) (v : S.loft l A) (d : R.knob m A) :
    (S.touch h).app v = d ↔ HasClose m v (tune d) := by
  constructor
  · rintro rfl; rw [tune_touch]; exact hasClose_gust m h v
  · rw [hasClose_iff m h]
    intro a
    apply Subtype.ext
    funext ⟨i,e,j,k,n⟩
    exact (a i e j k n).trans (by rw [tune_digit,dite_eq_left n.isLt])

variable (S)
abbrev Air (h : m ≤ l) := {i : S.Wing l // i ∉ Set.range (S.thread h)}

section
omit [NeZero m] [NeZero l]

noncomputable instance (h : m ≤ l) : Fintype (S.Air h) :=
  Fintype.ofFinite _

def ventilate (h : m ≤ l) : R.Dial m ⊕ S.Air h ≃ S.Wing l := by
  refine Equiv.ofBijective (Sum.elim (S.thread h) Subtype.val) ⟨?_,?_⟩
  · rintro (i|i) (j|j) e
    · exact congrArg _ (S.thread_inj h e)
    · exact (j.2 ⟨_,e⟩).elim
    · exact (i.2 ⟨_,e.symm⟩).elim
    · exact congrArg _ (Subtype.ext e)
  · intro i
    by_cases hi : i ∈ Set.range (S.thread h)
    · obtain ⟨j,rfl⟩ := hi; exact ⟨.inl j,rfl⟩
    · exact ⟨.inr ⟨i,hi⟩,rfl⟩
end

open Ground
variable (h : m ≤ l)
def waft : R.meadow (R.Dial m) ×ₛ R.meadow (S.Air h) ⟶ R.meadow (S.Wing l) where
  app d := Sum.elim d.1 d.2 ∘ (S.ventilate h).symm
  naturality _ _ := by
    funext i
    simp only [meadow, Function.comp_apply]
    cases (S.ventilate h).symm i <;> rfl


omit [NeZero m] [NeZero l] in
lemma waft_apply (d : R.meadow (R.Dial m) A) (w : R.meadow (S.Air h) A) (i) :
    (S.waft h).app (d,w) (S.ventilate h i) = Sum.elim d w i :=
  congrArg _ ((S.ventilate h).symm_apply_apply i)

def breeze : R.meadow (S.Air h) ⟶ R.meadow (S.Wing l) :=
  prod.lift (toPt _ ≫ R.still m ≫ R.dial m) (𝟙 _) ≫ S.waft h

def crowSub : Subsp (R.meadow (S.Air h)) where
  mem w := Good (pad ((S.breeze h).app w))
  map φ _ g := by
    rw [Hom.naturality]; exact g.map_pad _

abbrev crow := (S.crowSub h).space
abbrev plume := (S.crowSub h).ι

set_option backward.isDefEq.respectTransparency.types false in
omit [NeZero m] in
private lemma air_congr {v w : S.Wing l → R.Coord A}
    (g : ∀ i : S.Air h, v i.1 = w i.1) (b) :
    low (pad v) (.inl b) = low (pad w) (.inl b) := by
  refine funext fun e => Matrix.ext fun j k => ?_
  simp only [low,Matrix.of_apply,pad]
  split
  · rfl
  · apply g ⟨_,?_⟩
    rintro ⟨⟨i,_,_,_,_⟩,he⟩
    simp [thread,windDigit] at he

lemma good_iff_air (v : S.Wing l → R.Coord A) :
    Good (pad v) ↔ (R.knobSub m).mem (v ∘ S.thread h) ∧
      (S.crowSub h).mem (v ∘ Subtype.val) := by
  let w := (S.breeze h).app (v ∘ Subtype.val)
  change _ ↔ _ ∧ Good (pad w)
  have a (i : S.Air h) : w i.1 = v i.1 := S.waft_apply h _ _ (.inr i)
  have b : (R.knobSub m).mem (w ∘ S.thread h) := by
    have e : w ∘ S.thread h = ((R.still m).app ()).1 :=
      funext fun i => S.waft_apply h _ _ (.inl i)
    rw [e]; exact ((R.still m).app ()).2
  rw [S.legal h,w |> S.legal h]
  simp only [b,S.air_congr h a,and_true]
  exact and_comm

def liftCrow : S.loft l ⟶ S.crow h where
  app v := ⟨_,((S.good_iff_air h _).mp v.2).2⟩
  naturality _ _ := rfl

def perch : R.knob m ×ₛ S.crow h ⟶ S.loft l where
  app d := ⟨(S.waft h).app (d.1.1,d.2.1), (S.good_iff_air h _).mpr (by
    have a : (S.waft h).app (d.1.1,d.2.1) ∘ S.thread h = d.1.1 :=
      funext fun i => S.waft_apply h _ _ (.inl i)
    have b : (S.waft h).app (d.1.1,d.2.1) ∘ Subtype.val = d.2.1 :=
      funext fun i => S.waft_apply h _ _ (.inr i)
    rw [a,b]
    exact ⟨d.1.2,d.2.2⟩)⟩
  naturality φ d := Subtype.ext ((S.waft h).naturality φ (d.1.1,d.2.1))

lemma touch_perch (d : R.knob m A) (w : S.crow h A) :
    (S.touch h).app ((S.perch h).app (d,w)) = d :=
  Subtype.ext (funext fun i => S.waft_apply h _ _ (.inl i))

lemma liftCrow_perch (d : R.knob m A) (w : S.crow h A) :
    (S.liftCrow h).app ((S.perch h).app (d,w)) = w :=
  Subtype.ext (funext fun i => S.waft_apply h _ _ (.inr i))

lemma perch_liftCrow (v : S.loft l A) :
    (S.perch h).app ((S.touch h).app v,(S.liftCrow h).app v) = v := by
  refine Subtype.ext (funext fun j => ?_)
  obtain ⟨i,rfl⟩ := (S.ventilate h).surjective j
  cases i <;> exact S.waft_apply h _ _ _

instance : IsIso (S.perch h) :=
  ⟨prod.lift (S.touch h) (S.liftCrow h),
    Space.hom_ext (fun _ _ => Prod.ext (S.touch_perch ..) (S.liftCrow_perch ..)),
    Space.hom_ext (fun _ v => S.perch_liftCrow h v)⟩

lemma touch_zero :
    (S.touch h).app (A:=A) loft.zero = (R.still m).app () := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
