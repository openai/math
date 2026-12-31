module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hem
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-!
# Walk squares
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel Filter _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {U : UFrame I}
    {x : Years K S} {β : TempoBand U} {A : S.Patch} {g F : Face}

private theorem trail {D : Depot K} (t : D.Tracks x β A g F)
    (P : S.Pad U → S.Pad U → Prop)
    (edge : ∀ {i j n}, ((A.sector U g F).zone β).Tile i j n → P i j)
    (refl : ∀ {i}, A.Fits β g F i → P i i)
    (symm : ∀ {i j}, A.Fits β g F i → A.Fits β g F j →
      i.tempo = j.tempo → P i j → P j i)
    (trans : ∀ {i j k}, A.Fits β g F i → A.Fits β g F j → A.Fits β g F k →
      i.tempo ≤ j.tempo → j.tempo ≤ k.tempo → P i j → P j k → P i k)
    {i j} (hi : A.Fits β g F i) (hj : A.Fits β g F j) (h : i.tempo ≤ j.tempo) :
    P i j :=
  (Tram.Road.rec (motive := fun i j _ _ =>
      A.Fits β g F i ∧ A.Fits β g F j ∧ i.tempo ≤ j.tempo ∧ P i j)
    (edge := fun e => ⟨e.src,e.tgt,e.step.1,edge e⟩)
    (refl := fun v => ⟨v,v,le_rfl,refl v⟩)
    (symm := fun e _ v =>
      ⟨v.2.1,v.1,e.ge,symm v.1 v.2.1 e v.2.2.2⟩)
    (trans := fun _ _ v w =>
      ⟨v.1,w.2.1,v.2.2.1.trans w.2.2.1,
        trans v.1 w.1 w.2.1 v.2.2.1 w.2.2.1 v.2.2.2 w.2.2.2⟩)
    (t.road hi hj h)).2.2.2

private def asIso {D : Depot K} (t : D.Tracks x β A g F)
    {i j} (hi : A.Fits β g F i) (hj : A.Fits β g F j) (h : i.tempo = j.tempo) :
    (D.hub x g i).C ≅ (D.hub x g j).C :=
  ⟨D.walk x A g F i j, D.walk x A g F j i,
    (t.comp hi hj hi h.le h.ge).trans (t.id hi),
    (t.comp hj hi hj h.ge h.le).trans (t.id hj)⟩

omit [Serre.Available] in
private theorem stepSquare {C : Type*} [Category* C]
    {X Y Z X' Y' Z' : C} {f : X ⟶ Z} {g : Y ⟶ Z} {w : X ⟶ Y}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {w' : X' ⟶ Y'}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (p : w ≫ g = f) (p' : w' ≫ g' = f') (t : IsIso g')
    (a : x ≫ f' = f ≫ z) (b : y ≫ g' = g ≫ z) : CommSq w x y w' := by
  refine ⟨(cancel_mono g').mp ?_⟩
  rw [Category.assoc,Category.assoc,p',a,b,← Category.assoc,p]

variable {a b : x.Layouts} {p : x.Buttons} {s : ℕ → ℕ}
variable [SealLaw] [Lab.BookLaw] [EnlargeLaw] [DayLaw]
    [BareLaw] [Theme.GrowLaw]

theorem Years.Growth.walk (w : x.Growth U a b)
    (ha : (x.resize a).Ground β p s A g F)
    (hb : (x.resize b).Ground β p s A g F)
    {i j} (hi : A.Fits β g F i) (hj : A.Fits β g F j) (h : i.tempo ≤ j.tempo)
    (c : Seal.Mode) :
    CommSq ((bareDepot K c).walk (x.resize a) A g F i j)
      (x.enlarge U a b c g i.data) (x.enlarge U a b c g j.data)
      ((bareDepot K c).walk (x.resize b) A g F i j) := by
  have l := (bareLaw K c).toBasicLaw
  have ta := ha.tracks l
  have tb := hb.tracks l
  refine trail ta (fun i j => CommSq
      ((bareDepot K c).walk (x.resize a) A g F i j)
      (x.enlarge U a b c g i.data) (x.enlarge U a b c g j.data)
      ((bareDepot K c).walk (x.resize b) A g F i j))
    ?_ ?_ ?_ ?_ hi hj h
  · intro i j n t
    have u := ha.step l t
    have v := hb.step l t
    exact stepSquare u.eq v.eq v.iso
      (w.incl u.left v.left c) (w.incl u.right v.right c)
  · intro i v
    rw [ta.id v,tb.id v]
    exact ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
  · intro i j hi hj e u
    exact CommSq.horiz_inv (f := asIso ta hi hj e) (i := asIso tb hi hj e) u
  · intro i j k hi hj hk e f u v
    rw [← ta.comp hi hj hk e f, ← tb.comp hi hj hk e f]
    exact u.horiz_comp v

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
