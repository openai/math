module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Assemble
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Sum
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Null

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
A slot consists of the packets of a single word, possibly assembled from
many auxiliaries. They have all ranks, and within a slot rank determines
the tester isomorphism class.
-/

open Filter Program
open scoped Topology

/-- Year weight. -/
abbrev wt (p : e.Packet) := weight M p.val.box

/-- Rank limit. -/
abbrev rk (p : e.Packet) := rank M e.st.U p.val.box

lemma wt_tends (p : e.Packet) : Tendsto (wt p) e.st.U.f (𝓝 (rk p)) :=
  (parcel p).tends

lemma wt_nonneg (p : e.Packet) (i) : 0 ≤ wt p i := weight_nonneg ..

variable {p q : e.Packet}

lemma wt_plus (d : p.val.tag = q.val.tag) (i) :
    wt (plus d) i = wt p i + wt q i := weight_plus ..

lemma rk_plus (d : p.val.tag = q.val.tag) : rk (plus d) = rk p + rk q := by
  refine tendsto_nhds_unique (wt_tends _) ?_
  rw [funext (wt_plus d)]
  exact (wt_tends p).add (wt_tends q)

lemma rk_pair (d : Compatible p q) : rk (pair d) = rk p * rk q :=
  (parcel p).rank_mul (parcel q)

structure Slot (x : Word e) (p : e.Packet) : Prop where
  tag : p.val.tag = x.tag
  grade : ∀ᶠ i in e.st.U.f, ∀ j, ((p.val.box i).term j).g = deg (x.text i)

lemma Word.slot (x : Word e) : Slot x x.pkt := ⟨rfl,.of_forall fun _ _ => rfl⟩

namespace Slot
variable {x : Word e}

lemma sum (h : Slot x p) (k : Slot x q) :
    Slot x (plus (h.tag.trans k.tag.symm)) where
  tag := h.tag
  grade := by
    filter_upwards [h.grade,k.grade] with i g f
    rintro (j|j)
    · exact g j
    · exact f j

lemma single (x : Word e) (f : I → ℝ) (a : ∀ i, 0 ≤ f i) {r : ℝ}
    (t : Tendsto f e.st.U.f (𝓝 r)) :
    ∃ q, Slot x q ∧ wt q = f ∧ rk q = r ∧
      ∀ p, Slot x p → wt p = f → e.Basic → Nonempty (p ≅ q) := by
  choose X w using fun i => (M.bench i).has_rank _ (a i)
  have g : Tendsto (fun i => (M.bench i).rank (X i)) e.st.U.f (𝓝 r) :=
    (funext w).symm ▸ t
  let q : e.Packet := ⟨_, x.letter X (bounded_above g)⟩
  have u : wt q = f := funext fun i => (weight_word ..).trans (w i)
  refine ⟨q,⟨rfl,.of_forall fun _ _ => rfl⟩,u,tendsto_nhds_unique (wt_tends q) (u.symm ▸ t),?_⟩
  intro p h m b
  refine Nonempty.map Bridge.iso (bridge (r := e.region) h.tag (.of_forall fun _ => le_rfl) ?_)
  filter_upwards [h.grade,b.guard,b.bank] with i d c k
  exact seals_single c.2 k _ d ((w i).trans (congrFun m.symm i))

lemma rank (x : Word e) (r : ℝ) (h : 0 ≤ r) : ∃ p, Slot x p ∧ rk p = r :=
  let ⟨p,s,_,w,_⟩ := single x _ (fun _ => h) tendsto_const_nhds
  ⟨p,s,w⟩

lemma of_weight (b : e.Basic) (h : Slot x p) (k : Slot x q) (w : wt p = wt q) :
    Nonempty (p ≅ q) :=
  let ⟨_,_,_,_,f⟩ := single x _ (wt_nonneg q) (wt_tends q)
  ⟨(f p h w b).some ≪≫ (f q k rfl b).some.symm⟩

end Slot

/-- One comparison by a packet arrow becoming a unit. -/
def Comparing (c : Course e) (p q : e.Packet) :=
  ∃ f : p ⟶ q, IsIso (c.test.gen.map f)

def Equates (c : Course e) (flat : Prop) :=
  Relation.EqvGen (fun p q => (flat → c.test.label p = c.test.label q) ∧
    rk p = rk q ∧ Comparing c p q)

section
variable {c : Course e} {r : e.Packet} {flat : Prop}

lemma Comparing.ofIso (f : p ≅ q) : Comparing c p q :=
  ⟨f.hom,(c.test.gen.mapIso f).isIso_hom⟩

lemma Comparing.trans (h : Comparing c p q) (k : Comparing c q r) :
    Comparing c p r := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨f ≫ g,?_⟩
  rw [Functor.map_comp]
  infer_instance

lemma Comparing.equates (h : Comparing c p q) (l : flat → c.test.label p = c.test.label q)
    (s : rk p = rk q) : Equates c flat p q :=
  .rel _ _ ⟨l,s,h⟩

lemma Equates.symm (h : Equates c flat p q) : Equates c flat q p :=
  Relation.EqvGen.symm _ _ h

lemma Equates.trans (h : Equates c flat p q) (k : Equates c flat q r) :
    Equates c flat p r :=
  Relation.EqvGen.trans _ _ _ h k

lemma Equates.iso (h : Equates c flat p q) :
    Nonempty (c.test.gen.obj p ≅ c.test.gen.obj q) := by
  induction h with
  | rel _ _ h => obtain ⟨_,_,f,hf⟩ := h; exact ⟨asIso (c.test.gen.map f)⟩
  | refl => exact ⟨.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ h k => exact ⟨h.some ≪≫ k.some⟩

end

variable {c : Course e}

@[instance_reducible]
def gen (c : Course e) : e.Packet ⥤ c.test.T.Obj := c.test.gen

instance (c : Course e) : (gen c).Additive := inferInstanceAs c.test.gen.Additive

namespace Slot
variable [RoofLaw] {flat : Prop} (a : c.Basics flat) (b : e.Basic) {x : Word e}
include a b

lemma of_le (h : Slot x p) (k : Slot x q) (w : rk p = rk q) (l : wt p ≤ wt q) :
    Equates c flat p q := by
  have t : Tendsto (fun i => wt q i - wt p i) e.st.U.f (𝓝 0) := by
    simpa only [w,sub_self] using (wt_tends q).sub (wt_tends p)
  obtain ⟨r,j,u,s,_⟩ := single x _ (fun i => sub_nonneg.mpr (l i)) t

  have d := h.tag.trans j.tag.symm
  have eq : wt (plus d) = wt q := by
    funext i; rw [wt_plus, congrFun u i, add_sub_cancel]
  have i : Comparing c p (plus d) :=
    ⟨_,Plus.iso_inl d b (gen c) (zero_rank a r s)⟩
  have cmp := i.trans (.ofIso (of_weight b (h.sum j) k eq).some)
  exact cmp.equates (fun _ => congrArg e.head.lab (h.tag.trans k.tag.symm)) w

lemma of_rank (h : Slot x p) (k : Slot x q) (w : rk p = rk q) :
    Equates c flat p q := by
  have t : Tendsto (fun i => max (wt p i) (wt q i)) e.st.U.f (𝓝 (rk q)) := by
    simpa only [w,max_self] using (wt_tends p).max (wt_tends q)
  obtain ⟨r,j,u,s,_⟩ := single x _ (fun i => le_max_of_le_left (wt_nonneg p i)) t
  exact (of_le a b h j (w.trans s.symm) (by rw [u]; intro i; exact le_max_left ..)).trans
    (of_le a b k j s.symm (by rw [u]; intro i; exact le_max_right ..)).symm

end Slot

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
