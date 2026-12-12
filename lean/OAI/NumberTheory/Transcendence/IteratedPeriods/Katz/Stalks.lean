module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Connection

/-! # Coordinate splittings on stalks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open CategoryTheory

variable {ι J : Type} [SmallCategory J] {S : Sites.{0} J}

open CDGA

variable [Fintype ι] {A B : CDGA.{0}} {X : ι → CDGA.{0}} {n m : ℤ}

abbrev wedge (π : A.Hom B) (w : A.Piece 1) (e : n+1=m) :=
  JetData.wedge ⟨π,w⟩ e

structure Fil (π : A.Hom B) (w : ι → A.Piece 1) : Prop where
  surj n : Function.Surjective (π.component n)
  zero i : π.f (w i) = 0
  ker {n m : ℤ} (e : n+1=m) (x : A.Piece m) :
    π.component m x = 0 → ∃ y : ι → A.Piece n, ∑ i, wedge π (w i) e (y i) = x

structure Probe (π : A.Hom B) (w : ι → A.Piece 1)
    (f : ∀ i, A.Hom (X i)) (D : ∀ i, JetData (X i) B) : Prop extends Fil π w where
  comm (i x) : (D i).π.f ((f i).f x) = π.f x
  self i : (f i).f (w i) = (D i).w
  other i j : j ≠ i → (f i).f (w j) = 0

variable {π : A.Hom B} {w : ι → A.Piece 1}
  {f : ∀ i, A.Hom (X i)} {D : ∀ i, JetData (X i) B}

lemma Fil.π_wedge (h : Fil π w) i (e : n+1=m) x :
    π.component m (wedge π (w i) e x) = 0 := by
  apply GA.Piece.ext
  simp [wedge,h.zero]

lemma Fil.π_sum (h : Fil π w) (e : n+1=m) (y : ι → A.Piece n) :
    π.component m (∑ i, wedge π (w i) e (y i)) = 0 := by simp [h.π_wedge]

namespace Probe
variable (h : Probe π w f D)
include h

lemma square (i n x) : (D i).π.component n ((f i).component n x) = π.component n x :=
  GA.Piece.ext (h.comm i _)

lemma test [DecidableEq ι] i j (g : (D i).Good) (e : n+1=m) x :
    (f i).component m (wedge π (w j) e x) =
      g.incl e (if i = j then π.component n x else 0) := by
  split
  · subst j
    rw [← h.square i,g.incl_π]
    apply GA.Piece.ext
    simp [wedge,h.self]
  · rename_i hne
    rw [map_zero]
    apply GA.Piece.ext
    simp [wedge,h.other i j (Ne.symm hne)]

lemma test_sum i (g : (D i).Good) (e : n+1=m) (y : ι → A.Piece n) :
    (f i).component m (∑ j, wedge π (w j) e (y j)) =
      g.incl e (π.component n (y i)) := by
  classical
  simp [h.test i _ g, apply_ite (g.incl e)]

end Probe

variable {K : Cx.{0}} {g : ∀ i, (D i).Good}

structure Probed
    (π : A.Hom B)
    (f : ∀ i, A.Hom (X i))
    (p : K ⟶ₖ B.cx)
    (v : ∀ i, K ⟶ₖ (g i).cx)
    (ab : A.cx ⟶ₖ K)
    (r : ι → (n : ℤ) → B.Piece n →+ K.E n) : Prop where
  ext n {x y} : p.f n x = p.f n y →
    (∀ i, (v i).f n x = (v i).f n y) → x = y
  sq i n x : (g i).p.f n ((v i).f n x) = p.f n x
  p_ab n x : p.f n (ab.f n x) = π.component n x
  v_ab i n x : (v i).f n (ab.f n x) = ((f i).component n x,0)
  p_rel i n y : p.f n (r i n y) = 0
  v_rel [DecidableEq ι] i j n y : (v i).f n (r j n y) = (0,if i = j then y else 0)

namespace Probed
variable {p : K ⟶ₖ B.cx} {v : ∀ i, K ⟶ₖ (g i).cx} {ab : A.cx ⟶ₖ K}
  {r : ι → (n : ℤ) → B.Piece n →+ K.E n}
  (M : Probed π f p v ab r)
  (h : Probe π w f D)

include M h

lemma horizontal (e : n+1=m) (x : K.E m) (hq : ∀ i, ((v i).f m x).2 = 0) :
    ∃ y, ab.f m y = x := by
  obtain ⟨a,ha⟩ := h.surj m (p.f m x)
  have hop (i) : ∃ y, (g i).incl e (π.component n y) =
      ((v i).f m x).1 - (f i).component m a := by
    obtain ⟨b,hb⟩ := (g i).exists_incl_eq e
      (((v i).f m x).1 - (f i).component m a)
      (by rw [map_sub,h.square,ha,sub_eq_zero]; exact M.sq i _ _)
    obtain ⟨y,rfl⟩ := h.surj n b
    exact ⟨y,hb⟩
  choose y hy using hop
  refine ⟨(∑ i, wedge π (w i) e (y i)) + a, M.ext m ?_ (fun i => ?_)⟩
  · rw [M.p_ab,map_add,h.π_sum,zero_add,ha]
  · rw [M.v_ab,map_add,h.test_sum i (g i),hy,sub_add_cancel]
    exact Prod.ext rfl (hq i).symm

lemma second (reg : ∀ i, (D i).Regular) (e : n+1=m) (y : ι → A.Piece n) :
    ab.f m (∑ i, wedge π (w i) e (y i)) = 0 ↔ ∀ i, π.component n (y i) = 0 := by
  constructor
  · intro ha i
    have hv := congrArg ((v i).f m) ha
    rw [M.v_ab,map_zero,h.test_sum i (g i)] at hv
    apply (reg i).inj e
    rw [map_zero]
    exact congrArg Prod.fst hv
  · intro hy
    refine M.ext m ?_ (fun i => ?_)
    · rw [M.p_ab,h.π_sum,map_zero]
    · rw [M.v_ab,map_zero,h.test_sum i (g i),hy,map_zero]; rfl

lemma diff j (e : n+1=m) x :
    K.d e (r j n (π.component n x)) =
      r j m (B.diff e (π.component n x)) - ab.f m (wedge π (w j) e x) := by
  classical
  refine M.ext m ?_ (fun i => ?_)
  · rw [← p.comm,M.p_rel,map_zero,map_sub,M.p_rel,M.p_ab,h.π_wedge,sub_zero]
  · rw [← (v i).comm,map_sub,M.v_rel,M.v_rel,M.v_ab,h.test i j (g i)]
    refine Prod.ext ?_ ?_
    · change (X i).diff e 0 - _ = 0 - _
      rw [map_zero]; rfl
    · change B.diff e (if i = j then _ else _) = _ - 0
      rw [sub_zero,apply_ite (B.diff e),map_zero]

lemma sharp (reg : ∀ i, (D i).Regular) :
    SplitExtension π.cx (fun i => wedge π (w i)) p (fun i => (g i).q.comp (v i)) ab r where
  surj := h.surj
  first e x := ⟨h.ker e x,by rintro ⟨y,rfl⟩; exact h.π_sum e y⟩
  second := M.second h reg
  p_ab := M.p_ab
  q_ab i n x := congrArg Prod.snd (M.v_ab i n x)
  p_rel := M.p_rel
  q_rel i j n y := congrArg Prod.snd (M.v_rel j i n y)
  horizontal m := M.horizontal h (sub_add_cancel m 1)
  diff i _ _ e := M.diff h i e

end Probed

end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
