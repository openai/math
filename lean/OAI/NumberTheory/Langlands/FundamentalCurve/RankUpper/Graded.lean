module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.RankUpperUniversal
public import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.ShortPull
import OAI.NumberTheory.Langlands.AFExact

/-! # Graded filtrations in the abelian realization -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED bip
open scoped Ac

variable {C : Ac}

def packet {d : Type*} (L : d → C) : List d → C
  | [] => 0
  | x::xs => bip (L x) (packet L xs)

def rightZero (X : C) : IsoA (bip X 0) X :=
  ⟨fst, inl, by
    apply ext_in
    · simp
    · simp; exact ((IsZeroA.zero C).eq_to _).symm,
    by simp⟩

def packetAppend {d : Type*} (L : d → C) (xs ys : List d) :
    IsoA (bip (packet L xs) (packet L ys)) (packet L (xs ++ ys)) :=
  match xs with
  | [] => (swap ..).trans (rightZero _)
  | _ :: xs => (assoc ..).trans (bip.iso (.refl _) (packetAppend L xs ys))

def copiesAdd (X : C) (m n : ℕ) :
    IsoA (bip (copies X m) (copies X n)) (copies X (n+m)) :=
  match m with
  | 0 => (swap ..).trans (rightZero _)
  | m+1 => (assoc ..).trans (bip.iso (.refl _) (copiesAdd X m n))

variable [Abel C]

/-- Short exact realization. -/
def Slice (A B D : C) : Prop := ∃ (i : Mor A B) (p : Mor B D), ShortExactA i p

variable {A B D X Y Z : C}

theorem Slice.iso (s : Slice A B D) (a : IsoA A X) (b : IsoA B Y) (d : IsoA D Z) :
    Slice X Y Z := by
  obtain ⟨i,p,h⟩ := s
  refine ⟨a.inv ≫ₐ i ≫ₐ b.hom, b.inv ≫ₐ p ≫ₐ d.hom, h.of_iso a b d ?_ ?_⟩ <;> simp

theorem Slice.stay (X : C) : Slice X X 0 :=
  (show Slice X (bip X 0) 0 from ⟨_,_,short_inl ..⟩).iso (.refl _) (rightZero X) (.refl _)

theorem short_map {i : Mor A B} {p : Mor B D} {j : Mor X Y} {q : Mor Y Z}
    (h : ShortExactA i p) (k : ShortExactA j q) :
    ShortExactA (bip.map i j) (bip.map p q) where
  monic _ _ e := by
    apply el_ext
    · exact h.monic (by simpa using congrArg fst.act e)
    · exact k.monic (by simpa using congrArg snd.act e)
  exact x := by
    constructor
    · intro e
      obtain ⟨a,ha⟩ := (h.exact _).mp (by simpa using congrArg fst.act e)
      obtain ⟨b,hb⟩ := (k.exact _).mp (by simpa using congrArg snd.act e)
      exact ⟨pair a b, by simp [ha,hb]⟩
    · rintro ⟨y,rfl⟩
      simp
      exact ⟨(h.exact _).mpr ⟨_,rfl⟩, (k.exact _).mpr ⟨_,rfl⟩⟩
  epic x := by
    obtain ⟨a,ha⟩ := h.epic (fst.act x)
    obtain ⟨b,hb⟩ := k.epic (snd.act x)
    exact ⟨pair a b, by simp [ha,hb]⟩

theorem Slice.sum (s : Slice A B D) (t : Slice X Y Z) :
    Slice (bip A X) (bip B Y) (bip D Z) := by
  obtain ⟨i,p,h⟩ := s
  obtain ⟨j,q,k⟩ := t
  exact ⟨_,_,short_map h k⟩

/-- Grading in the realization. -/
inductive Graded : C → List C → Prop
  | nil {X : C} (h : IsZeroA X) : Graded X []
  | cons {X Y Z : C} {l} (s : Slice Y X Z) (g : Graded Y l) : Graded X (Z :: l)

namespace Graded

variable {l l' : List C}

theorem iso (g : Graded X l) (e : IsoA X Y) : Graded Y l :=
  match g with
  | nil h => .nil (h.of_iso e.symm)
  | cons s g => .cons (s.iso (.refl _) e (.refl _)) g

theorem one (X : C) : Graded X [X] :=
  (cons (show Slice 0 (bip X 0) X from ⟨_,_,short_inr ..⟩)
    (.nil (.zero _))).iso (rightZero _)

theorem two (X Y : C) : Graded (bip X Y) [X,Y] :=
  .cons ⟨_,_,short_inr ..⟩ (one _)

theorem append (s : Slice X Y Z) (g : Graded Z l) (k : Graded X l') : Graded Y (l ++ l') := by
  induction g generalizing Y with
  | nil h =>
    obtain ⟨i,p,e⟩ := s
    have epi : i.Epic := fun y => (e.exact _).mp (h.all_eq_zero _)
    exact k.iso (e.monic.isIso epi).iso
  | cons t _ ih =>
    obtain ⟨i,p,e⟩ := s
    obtain ⟨v,q,f⟩ := t
    obtain ⟨_,_,_,_,u⟩ := e.exists_pull v
    exact .cons ⟨_,_,u.short f⟩ (ih ⟨_,_,u.top⟩)

theorem refine (g : Graded Y (l ++ X :: l')) {p : List C} (k : Graded X p) :
    Graded Y (l ++ (p ++ l')) := by
  induction l generalizing Y with
  | nil => cases g; rename_i s g; exact append (l := p) s k g
  | cons a l ih => cases g; rename_i s g; exact .cons s (ih g)

theorem changeGrades {d : Type*} {l : List d} {L L' : d → C} (g : Graded X (l.map L))
    (h : ∀ i, IsoA (L i) (L' i)) : Graded X (l.map L') := by
  induction l generalizing X with
  | nil => exact g
  | cons x l ih =>
    cases g; rename_i s g
    exact .cons (s.iso (.refl _) (.refl _) (h x)) (ih g)

theorem merge {d : Type*} {p q r : List (List d)} {L : d → C}
    (g : Graded X (p.map (packet L))) (k : Graded Y (q.map (packet L))) (h : Interleave p q r) :
    Graded (bip X Y) (r.map (packet L)) := by
  induction h generalizing X Y with
  | nil =>
    cases g; cases k; rename_i hx hy
    exact .nil (hx.of_iso ((bip.iso (.refl _) hy.isoZero).trans (rightZero _)))
  | left _ ih =>
    cases g; rename_i s g
    exact .cons ((s.sum (.stay _)).iso (.refl _) (.refl _) (rightZero _)) (ih g k)
  | right _ ih =>
    cases k; rename_i s k
    exact .cons (((Slice.stay _).sum s).iso (.refl _) (.refl _)
      ((swap ..).trans (rightZero _))) (ih g k)
  | both _ ih =>
    cases g; rename_i s g
    cases k; rename_i t k
    exact .cons ((s.sum t).iso (.refl _) (.refl _) (packetAppend ..)) (ih g k)

end Graded

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
