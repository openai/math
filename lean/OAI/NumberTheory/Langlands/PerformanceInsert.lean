module

public import OAI.NumberTheory.Langlands.Active.Panel

/-!
# A proxy preserves the subimage

Our ambient comparison acts on wires; its compatibility with actual
seed readings follows on subobjects from the static lift property.
Here elementary split version (also handles identity inclusions).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Active
open scoped Ac

variable {C A : Ac}

/-- Hom carries the subimage into the subimage. -/
def Carries {x y v w : C} (i : Mor x v) (j : Mor y w) (f : Mor v w) : Prop :=
  ∃ g, g ≫ₐ j = i ≫ₐ f

namespace Carries

variable {x y v w s t : C} {i : Mor x v} {j : Mor y w} {k : Mor s t} {f : Mor v w}

lemma seq {g : Mor w t} (h : Carries i j f) (l : Carries j k g) :
    Carries i k (f ≫ₐ g) := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,d⟩ := l
  exact ⟨a ≫ₐ b, by rw [Mor.seq_assoc,d,raₐ% e]⟩

lemma add {g : Mor v w} (h : Carries i j f) (l : Carries i j g) :
    Carries i j (f + g) := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,d⟩ := l
  exact ⟨a+b, by rw [Mor.add_seq,e,d,Mor.seq_add]⟩

lemma zero (i : Mor x v) (j : Mor y w) : Carries i j 0 :=
  ⟨0, by simp⟩

lemma proj {r s} (e : i ≫ₐ r = aid _) (d : (r ≫ₐ i) ≫ₐ f = f ≫ₐ s ≫ₐ j) :
    Carries i j f :=
  ⟨i ≫ₐ f ≫ₐ s, by
    rw [Mor.seq_assoc,Mor.seq_assoc,← d,Mor.seq_assoc r,raₐ% e]⟩

end Carries

def Piece {x v : C} (i : Mor x v) : Prop := ∃ r, i ≫ₐ r = aid _

lemma Piece.cancel {x v w : C} {i : Mor x v} (h : Piece i)
    {f g : Mor w x} (e : f ≫ₐ i = g ≫ₐ i) : f = g := by
  obtain ⟨r,h⟩ := h
  simpa only [h,Mor.seq_aid] using (raₐ% e) r

lemma Carries.iso {x y v w : C} {i : Mor x v} {j : Mor y w}
    (hi : Piece i) (hj : Piece j) (e : IsoA v w) (p : Carries i j e.hom) (q : Carries j i e.inv) :
    ∃ f : IsoA x y, f.hom ≫ₐ j = i ≫ₐ e.hom := by
  obtain ⟨a,r⟩ := p
  obtain ⟨b,s⟩ := q
  refine ⟨⟨a,b,hi.cancel ?_,hj.cancel ?_⟩,r⟩
  · rw [Mor.seq_assoc,s,raₐ% r,IsoA.hom_inv,Mor.seq_aid,Mor.aid_seq]
  · rw [Mor.seq_assoc,r,raₐ% s,IsoA.inv_hom,Mor.seq_aid,Mor.aid_seq]

end OAI.NumberTheory.Langlands.Active
namespace OAI.NumberTheory.Langlands.ActionA.ModData

open scoped Ac
open Active

variable {A C : Ac} [Tensor A] {F : AF A C} {T : ActionA C A}
  (z : (regular A).ModData T F) {X Y : A} {x y : C}

def aug (i : Mor x (F X)) (a : A) : Mor (T x a) (F (X ⊗ₒ a)) :=
  T.map i (aid a) ≫ₐ (z.zip X a).hom

lemma aug_map {i : Mor x (F X)} {j : Mor y (F Y)} {f : Mor x y}
    {g : Mor (F X) (F Y)} (d : f ≫ₐ j = i ≫ₐ g) (a : A) :
    T.map f (aid a) ≫ₐ z.aug j a = z.aug i a ≫ₐ z.active.wr g a := by
  rw [aug, ← Mor.seq_assoc, ← T.map_seq, d,T.map_seq,Mor.seq_assoc,← zip_right]
  exact (Mor.seq_assoc ..).symm

lemma aug_cross (i : Mor x (F X)) {a b} (f : Mor a b) :
    T.map (aid _) f ≫ₐ z.aug i b = z.aug i a ≫ₐ z.active.wl X (F.map f) := by
  rw [aug,aug,Mor.seq_assoc,z.active.wl_passive,z.zip_left]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, ← T.map_seq,← T.map_seq]
  simp

lemma aug_unit (i : Mor x (F X)) :
    z.aug i _ ≫ₐ F.map (tRUnit _).hom = (T.unit x).hom ≫ₐ i := by
  rw [aug,Mor.seq_assoc,zip_unit,T.unit_nat]

lemma aug_assoc (i : Mor x (F X)) (a b) :
    z.aug (z.aug i a) b ≫ₐ F.map (tAssoc _ _ _).hom =
      (T.assoc x a b).hom ≫ₐ z.aug i _ := by
  unfold aug
  rw [Mor.seq_assoc,← Mor.aid_seq (aid b),T.map_seq,Mor.seq_assoc,
      zip_assoc,raₐ% T.assoc_nat,tMap_aid]

private lemma proj {i : Mor x (F X)} {r} (h : i ≫ₐ r = aid _) (a : A) :
    ∃ s, z.aug i a ≫ₐ s = aid _ ∧ s ≫ₐ z.aug i a = z.active.wr (r ≫ₐ i) a := by
  refine ⟨(z.zip _ _).inv ≫ₐ T.map r (aid a), ?_, ?_⟩
  · rw [aug,Mor.seq_assoc,raₐ% IsoA.hom_inv,← T.map_seq,h,Mor.aid_seq,T.map_aid]
  · apply (z.zip _ _).hom_isIso.cancel_left.mp
    rw [zip_right,aug,Mor.seq_assoc,raₐ% IsoA.hom_inv,← Mor.seq_assoc,← T.map_seq,Mor.aid_seq]

lemma aug_piece {i : Mor x (F X)} (hi : Piece i) (a : A) : Piece (z.aug i a) := by
  obtain ⟨_,h⟩ := hi
  obtain ⟨_,e,_⟩ := z.proj h a
  exact ⟨_,e⟩

variable (B : z.active.Bank)

/-- Splitting exists, with fresh columns available for the projector. -/
def Clean (i : Mor x (F X)) : Prop :=
  ∃ r, i ≫ₐ r = aid _ ∧ ∀ a,
    B.Split a (fun p q => z.active.Commute (r ≫ₐ i) p ∧ z.active.Commute (r ≫ₐ i) q)

variable {z B} {i : Mor x (F X)} {j : Mor y (F Y)} {a : A}

lemma Clean.piece (ci : z.Clean B i) : Piece i :=
  ci.imp (fun _ => And.left)

lemma switch (ci : z.Clean B i) (cj : Piece j)
    (e : IsoA (F (X ⊗ₒ a)) (F Y))
    (P : ∀ p : Out F a, B.ok p → Carries j i (e.inv ≫ₐ z.active.headOut X p))
    (Q : ∀ q : In F a, B.ok q → Carries i j (z.active.headIn X q ≫ₐ e.hom)) :
    ∃ f : IsoA (T x a) y, f.hom ≫ₐ j = z.aug i a ≫ₐ e.hom := by
  apply Carries.iso (z.aug_piece ci.piece _) cj
  · obtain ⟨r,h,c⟩ := ci
    obtain ⟨s,h',d⟩ := z.proj h a
    suffices Carries (z.aug i a) j (z.active.wl _ (aid _) ≫ₐ e.hom) by simpa
    refine c a (fun g => Carries (z.aug i a) j (z.active.wl _ g ≫ₐ e.hom))
      (by simp [Carries.zero])
      (fun _ _ u v => by rw [wl_add,Mor.add_seq]; exact u.add v)
      (fun p q _ hq pq => ?_)

    rw [← head_pair,Mor.seq_assoc]
    apply Carries.seq _ (Q q hq)
    apply Carries.proj (s := r) h'
    rw [d, slide_out _ pq.1]
  · obtain ⟨r,h,c⟩ := ci
    obtain ⟨s,h',d⟩ := z.proj h a
    suffices Carries j (z.aug i a) (e.inv ≫ₐ z.active.wl _ (aid _)) by simpa
    refine c a (fun g => Carries j (z.aug i a) (e.inv ≫ₐ z.active.wl _ g))
      (by simp [Carries.zero])
      (fun _ _ u v => by rw [wl_add,Mor.seq_add]; exact u.add v)
      (fun p q hp _ pq => ?_)
    rw [← head_pair,← Mor.seq_assoc]
    apply (P p hp).seq
    apply Carries.proj (s := s) h
    rw [d,slide_in _ pq.2]

end OAI.NumberTheory.Langlands.ActionA.ModData
