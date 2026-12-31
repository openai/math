module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Seal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Sum
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Candidate

/-!
# Single-word slots (adapted from `PIT.Upper.TesterSlot`)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Limits DG Filter Topology

abbrev wt (p : S.Packet) := weight M p.val.box
abbrev rk (p : S.Packet) := S.test.rank p
abbrev val (p : S.Packet) := S.test.gen.obj p

lemma rk_zero [RoofLaw] (p : S.Packet) (z : rk p = 0) : IsZero (val p) :=
  let r := zeroBoard_runs p
  S.test.zero_of_null_cube r.cube (S.test.null_of_rel ⟨_,_,r,.root r (.inl ⟨rfl,z⟩),rfl⟩) ⊥

structure Word (S : Stock M) extends Upper.Word S.E where
  policy : S.policy text

namespace Word

@[implicit_reducible]
def pkt (x : S.Word) : S.Packet :=
  ⟨x.toWord.pkt.val,
   ⟨.ofParcel (Upper.parcel x.toWord.pkt), show S.policy (Upper.addr x.toWord.pkt) by
     rw [Upper.Word.addr_eq]; exact x.policy⟩⟩

lemma tokens_pkt (x : S.Word) : tokens x.pkt = x.text := x.toWord.addr_eq

lemma rank (x : S.Word) : rk x.pkt = 1 := x.toWord.rank_eq

lemma compatible (x : S.Word) (a : S.Ideal) {p : S.Packet}
    (d : Away S.s x.text (tokens p)) : Compatible x.pkt p :=
  compat a (x.tokens_pkt.symm ▸ d)

end Word

structure Slot (x : S.Word) (p : S.Packet) : Prop where
  tag : p.val.tag = x.tag
  grade : ∀ᶠ i in S.U.f, ∀ j, ((p.val.box i).term j).g = deg (x.text i)

namespace Slot

variable {p q r : S.Packet} {x : S.Word} (b : S.E.Basic)

lemma bridge (t : p.val.tag.width = q.val.tag.width)
    (h : ∀ᶠ i in S.U.f, ∃ f : Upper.YMat M i (p.val.box i) (q.val.box i), ∃ g,
      Upper.Seals S.E.guard S.w.region i f g) : Nonempty (p ≅ q) := by
  choose! f g k using (fun i (z : ∃ f : Upper.YMat M i (p.val.box i) (q.val.box i), ∃ g,
    Upper.Seals S.E.guard S.w.region i f g) => z)
  have h := h.mono k
  have u : Upper.Sealed S.E S.w.region (p := p.val.box) (q := q.val.box)
      (fun i _ => f i) := h.mono fun _ z _ => z.forth
  have v : Upper.Sealed S.E S.w.region (p := q.val.box) (q := p.val.box)
      (fun i _ => g i) := h.mono fun _ z _ => z.fro
  exact ⟨Program.arrowIso (go t.le u.uses) (go t.ge v.uses)
    (h.mono fun _ z _ => z.to_fro) (h.mono fun _ z _ => z.fro_to)⟩

include b

private lemma single (x : S.Word) (f : I → ℝ) (a : ∀ i, 0 ≤ f i) {r : ℝ}
    (t : Tendsto f S.U.f (𝓝 r)) :
    ∃ q, Slot x q ∧ wt q = f ∧ rk q = r ∧
      ∀ p, Slot x p → wt p = f → Nonempty (p ≅ q) := by
  choose X w using fun i => (M.bench i).has_rank _ (a i)
  let v := x.toWord.letter X (bounded_above ((funext w).symm ▸ t))
  let q : S.Packet := ⟨_,⟨.ofParcel (S.E.ok_iff.mp v), show S.policy (Batch.word _ _).use by
    rw [Batch.use_word]; exact x.policy⟩⟩
  have u : wt q = f := funext fun i => (weight_word ..).trans (w i)
  have tor : Tendsto (wt q) S.U.f (𝓝 r) := u.symm ▸ t
  refine ⟨q,⟨rfl,.of_forall fun _ _ => rfl⟩,u,tendsto_nhds_unique (broad q).tends tor,?_⟩
  intro p h m
  apply bridge (congrArg Entry.width h.tag)
  filter_upwards [h.grade,b.guard,b.bank] with i d c k
  exact Upper.seals_single c.2 k _ d ((w i).trans (congrFun m.symm i))

lemma realize (x : S.Word) (r : ℝ) (h : 0 ≤ r) : ∃ p, Slot x p ∧ rk p = r :=
  let ⟨p,s,_,w,_⟩ := single b x _ (fun _ => h) tendsto_const_nhds
  ⟨p,s,w⟩

lemma weight_iso (h : Slot x p) (g : Slot x q) (w : wt p = wt q) : Nonempty (p ≅ q) :=
  let ⟨_,_,_,_,i⟩ := single b x _ (weight_nonneg _ _) (broad q).tends
  ⟨(i p h w).some ≪≫ (i q g rfl).some.symm⟩

omit b in
private lemma sum_iso {C : Type} [SmallCategory C] [Preadditive C]
    {D : Type} [SmallCategory D] [Preadditive D] [HasBinaryBiproducts D]
    (F : C ⥤ D) [F.Additive]
    {X Y Z : C} (i : X ⟶ Z) (j : Y ⟶ Z) (f : Z ⟶ X) (g : Z ⟶ Y)
    (a : i ≫ f = 𝟙 _) (b : i ≫ g = 0) (c : j ≫ f = 0) (d : j ≫ g = 𝟙 _)
    (e : f ≫ i + g ≫ j = 𝟙 _) : Nonempty (F.obj Z ≅ F.obj X ⊞ F.obj Y) := by
  refine ⟨⟨biprod.lift (F.map f) (F.map g), biprod.desc (F.map i) (F.map j), ?_,?_⟩⟩
  · rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, e, F.map_id]
  · ext <;> simp [← F.map_comp,a,b,c,d]

/-- Adding repetitions in the same slot. Raw packet biproduct. -/
def Added (p q r : S.Packet) :=
  r.val = p.val.plus q.val ∧
    ∃ (i : p ⟶ r) (j : q ⟶ r) (f : r ⟶ p) (g : r ⟶ q),
      i ≫ f = 𝟙 _ ∧ i ≫ g = 0 ∧ j ≫ f = 0 ∧ j ≫ g = 𝟙 _ ∧ f ≫ i + g ≫ j = 𝟙 _

omit b in
lemma Added.iso (h : Added p q r) : Nonempty (val r ≅ val p ⊞ val q) := by
  let F : S.Packet ⥤ S.test.T.Obj := S.test.gen
  have : F.Additive := inferInstanceAs S.test.gen.Additive
  obtain ⟨_,_,_,_,_,a,b,c,d,e⟩ := h
  exact sum_iso F _ _ _ _ a b c d e

private lemma split_plus (k : p.val.tag = q.val.tag)
    (g : S.OK (p.val.plus q.val)) :
    Added p q ⟨_,g⟩ := by
  let w : S.Packet := ⟨_,g⟩
  have e : q.val.tag.width = w.val.tag.width := congrArg Entry.width k.symm
  have gogo (x y : S.Packet) (f) (t : x.val.tag.width ≤ y.val.tag.width)
      (s : Upper.Sealed S.E S.w.region f) :
      S.book.Go false x.val y.val f := go t s.uses
  have inl := gogo p w (fun i _ => Mat.inl _ _ (p.val.box i) (q.val.box i)) le_rfl
    (b.good.mono fun _ j _ => Upper.Seal.rows j (fun _ => .id j))
  have inr := gogo q w (fun i _ => Mat.inr _ _ (p.val.box i) (q.val.box i)) e.le
    (b.good.mono fun _ j _ => Upper.Seal.rows j (fun _ => .id j))
  have fst := gogo w p (fun i _ => Mat.fst _ _ (p.val.box i) (q.val.box i)) le_rfl
    (b.good.mono fun _ j _ => Upper.Seal.cols j (fun _ => .id j))
  have snd := gogo w q (fun i _ => Mat.snd _ _ (p.val.box i) (q.val.box i)) e.ge
    (b.good.mono fun _ j _ => Upper.Seal.cols j (fun _ => .id j))
  refine ⟨rfl,S.book.arrow _ _ _,S.book.arrow _ _ _,S.book.arrow _ _ _,S.book.arrow _ _ _,
    (S.book.arrow_comp inl fst).trans ?_,(S.book.arrow_comp inl snd).trans ?_,
    (S.book.arrow_comp inr fst).trans ?_,(S.book.arrow_comp inr snd).trans ?_,?_⟩
  · exact congrArg (S.book.arrow _ _) (MX.ext fun _ _ => Mat.inl_fst ..)
  · exact (congrArg _ (MX.ext fun _ _ => Mat.inl_snd ..)).trans (map_zero _)
  · exact (congrArg _ (MX.ext fun _ _ => Mat.inr_fst ..)).trans (map_zero _)
  · exact congrArg (S.book.arrow _ _) (MX.ext fun _ _ => Mat.inr_snd ..)
  · rw [S.book.arrow_comp fst inl,S.book.arrow_comp snd inr,← map_add]
    exact congrArg (S.book.arrow _ _) (MX.ext fun _ _ => Mat.plus_total ..)

variable (a : S.Ideal)

include a

private lemma sum (hp : Slot x p) (hq : Slot x q) :
    ∃ r, Slot x r ∧ wt r = wt p + wt q ∧ rk r = rk p + rk q ∧
      Added p q r := by
  let y := p.val.plus q.val
  have k : y.tag = q.val.tag := hp.tag.trans hq.tag.symm
  have w : weight M y.box = wt p + wt q := funext (Upper.weight_plus _ _ _)
  have t : Tendsto (weight M y.box) S.U.f (𝓝 (rk p + rk q)) := by
    rw [w]; exact (broad p).tends.add (broad q).tends
  have i : In S.s y.box.use (together (tokens p) (tokens q)) := by
    refine .of_forall fun i => Batch.use_subset _ _ ?_
    rintro (j|j)
    · exact (p.val.box.subset_use i j).trans Finset.subset_union_left
    · exact (q.val.box.subset_use i j).trans Finset.subset_union_right
  have u := (holds p).join a (holds q)
  have g : S.OK y := by
    have f := u.used.mono i
    refine ⟨⟨⟨(broad p).approaches, f.toAllowed, ?_⟩, f, bounded_above t⟩,a.mono u.policy i⟩
    filter_upwards [(broad p).term,(broad q).term] with i l r
    rintro (j|j)
    · exact l j
    · rw [k]; exact r j
  refine ⟨⟨_,g⟩,⟨hp.tag,?_⟩,w,tendsto_nhds_unique (broad _).tends t,split_plus b k g⟩
  filter_upwards [hp.grade,hq.grade] with i l r
  rintro (j|j)
  · exact l j
  · exact r j

def Padded (x : S.Word) (p q : S.Packet) :=
  Slot x q ∧ ∃ r, Slot x r ∧ rk r = 0 ∧ Added p r q

private lemma pad (h : Slot x p)
    (f : I → ℝ) (l : wt p ≤ f) (t : Tendsto f S.U.f (𝓝 (rk p))) :
    ∃ q, Padded x p q ∧ wt q = f := by
  have t : Tendsto (f - wt p) S.U.f (𝓝 (rk p - rk p)) :=
    t.sub (broad p).tends
  rw [sub_self] at t
  obtain ⟨r,j,u,s,_⟩ := single b x (f - wt p) (fun i => sub_nonneg.mpr (l i)) t
  obtain ⟨y,k,e,_,d⟩ := sum b a h j
  rw [u, add_sub_cancel] at e
  exact ⟨_,⟨k,_,j,s,d⟩,e⟩

lemma padding (h : Slot x p) (g : Slot x q) (w : rk p = rk q) :
    ∃ p' q', Padded x p p' ∧ Padded x q q' ∧ Nonempty (p' ≅ q') := by
  have t : Tendsto (fun i => max (wt p i) (wt q i)) S.U.f (𝓝 (max (rk p) (rk q))) :=
    (broad p).tends.max (broad q).tends
  rw [w,max_self] at t
  obtain ⟨q',k,e⟩ := pad b a g _ (fun _ => le_max_right ..) t
  rw [← w] at t
  obtain ⟨p',j,d⟩ := pad b a h _ (fun _ => le_max_left ..) t
  exact ⟨_,_,j,k,weight_iso b j.1 k.1 (d.trans e.symm)⟩

variable [RoofLaw]

omit a b in
lemma Padded.identified (h : Padded x p q) :
    ∃ (i : p ⟶ q) (f : q ⟶ p),
      IsIso (S.test.gen.map i) ∧ IsIso (S.test.gen.map f) := by
  obtain ⟨_,r,_,z,_,i,j,f,g,k,_,_,_,e⟩ := h
  let F : S.Packet ⥤ S.test.T.Obj := S.test.gen
  have : F.Additive := inferInstanceAs S.test.gen.Additive
  have s : F.map i ≫ F.map f = 𝟙 _ := by rw [← F.map_comp,k,F.map_id]
  have m : F.map j = 0 := (rk_zero _ z).eq_of_src ..
  apply_fun F.map at e
  rw [F.map_add,F.map_comp,F.map_comp,m,comp_zero,add_zero,F.map_id] at e
  exact ⟨i,f,⟨_,s,e⟩,⟨_,e,s⟩⟩

lemma identified (h : Slot x p) (g : Slot x q) (w : rk p = rk q) :
    ∃ i : p ⟶ q, IsIso (S.test.gen.map i) := by
  obtain ⟨p',q',j,k,⟨e⟩⟩ := padding b a h g w
  obtain ⟨i,_,_,_⟩ := j.identified
  obtain ⟨_,f,_,_⟩ := k.identified
  refine ⟨i ≫ e.hom ≫ f,?_⟩
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

lemma of_rank (h : Slot x p) (g : Slot x q) (w : rk p = rk q) :
    Nonempty (val p ≅ val q) := by
  obtain ⟨i,_⟩ := identified b a h g w
  exact ⟨asIso (S.test.gen.map i)⟩

end Slot

def Routed (p : S.Packet) (x : S.Word) :=
  ∃ r, Slot x r ∧ rk p = rk r ∧ Nonempty (val p ≅ val r)

lemma split [RoofLaw] (b : S.E.Basic) (a : S.Ideal)
    {p q r : S.Packet} {x : S.Word}
    (h : Routed p x) (k : Routed q x) (g : Routed r x)
    (w : rk p = rk q + rk r) :
    Nonempty (val p ≅ val q ⊞ val r) := by
  obtain ⟨_,hp,u,⟨i⟩⟩ := h
  obtain ⟨_,hq,v,⟨j⟩⟩ := k
  obtain ⟨_,hr,z,⟨k⟩⟩ := g
  obtain ⟨_,s,_,e,d⟩ := Slot.sum b a hq hr
  obtain ⟨l⟩ := Slot.of_rank b a hp s (by rw [e, ← u, ← v, ← z, w])
  exact ⟨i ≪≫ l ≪≫ d.iso.some ≪≫ biprod.mapIso j.symm k.symm⟩

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
