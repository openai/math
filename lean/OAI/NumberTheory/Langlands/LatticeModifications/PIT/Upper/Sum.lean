module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Addr
public import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
Plus of packets at equal tag gives a biproduct.
-/

open Program Filter
open scoped Ac Topology

lemma weight_plus (M : Machine I) (p q) (i) :
    weight M (Batch.plus p q) i = weight M p i + weight M q i := by
  change (∑ _ : (p i).idx ⊕ (q i).idx, _) = _
  rw [Fintype.sum_sum_type]
  rfl

variable {p q : e.Packet}

lemma plus_ok (d : p.val.tag = q.val.tag) :
    e.program.ok (p.val.plus q.val) := by
  let r := p.val.plus q.val
  have u : Own e r.box.use := by
    refine ((own p).join (own q)).of (.of_forall fun i => Batch.use_subset _ _ ?_)
    rintro (j|j)
    · exact (p.val.box.subset_use i j).trans Finset.subset_union_left
    · exact (q.val.box.subset_use i j).trans Finset.subset_union_right
  refine e.ok_iff.mpr ⟨⟨(parcel p).approaches,u.toAllowed,?_⟩,u,?_⟩
  · filter_upwards [(parcel p).term,(parcel q).term] with i h k
    rintro (j|j)
    · exact h j
    · rw [show (p.val.plus q.val).tag = q.val.tag from d]; exact k j
  · change ∃ c, ∀ᶠ i in e.st.U.f, weight M (p.val.box.plus q.val.box) i ≤ c
    rw [show _ = _ from funext (weight_plus M p.val.box q.val.box)]
    exact bounded_above ((parcel p).tends.add (parcel q).tends)

@[instance_reducible]
def plus (d : p.val.tag = q.val.tag) : e.Packet :=
  ⟨_,plus_ok d⟩


namespace Plus

variable (d : p.val.tag = q.val.tag) (b : e.Basic)

def inl : MX M p.val.box (plus d).val.box :=
  fun i _ => Mat.inl _ _ (p.val.box i) (q.val.box i)

include b in
lemma go_inl : e.program.Go false p.val (plus d).val (inl d) := by
  refine Sealed.go (r := e.region) ?_ (.of_forall fun _ => le_rfl) rfl
  exact b.good.mono fun _ g _ => Seal.rows g (fun _ => .id g)

def inr : MX M q.val.box (plus d).val.box :=
  fun i _ => Mat.inr _ _ (p.val.box i) (q.val.box i)

include b in
lemma go_inr : e.program.Go false q.val (plus d).val (inr d) := by
  refine Sealed.go (r := e.region) ?_ (.of_forall fun _ => le_rfl) d.symm
  exact b.good.mono fun _ g _ => Seal.rows g (fun _ => .id g)

def fst : MX M (plus d).val.box p.val.box :=
  fun i _ => Mat.fst _ _ (p.val.box i) (q.val.box i)

include b in
lemma go_fst : e.program.Go false (plus d).val p.val (fst d) := by
  refine Sealed.go (r := e.region) ?_ (.of_forall fun _ => le_rfl) rfl
  exact b.good.mono fun _ g _ => Seal.cols g (fun _ => .id g)

def snd : MX M (plus d).val.box q.val.box :=
  fun i _ => Mat.snd _ _ (p.val.box i) (q.val.box i)

include b in
lemma go_snd : e.program.Go false (plus d).val q.val (snd d) := by
  refine Sealed.go (r := e.region) ?_ (.of_forall fun _ => le_rfl) d
  exact b.good.mono fun _ g _ => Seal.cols g (fun _ => .id g)


@[instance_reducible]
def cone : BinaryBicone p q where
  pt := plus d
  inl := e.program.arrow _ _ (inl d)
  inr := e.program.arrow _ _ (inr d)
  fst := e.program.arrow _ _ (fst d)
  snd := e.program.arrow _ _ (snd d)
  inl_fst := by
    rw [e.program.arrow_comp (go_inl d b) (go_fst d b), ← Program.arrow_id]
    refine congrArg _ ?_
    exact MX.ext fun _ _ => Mat.inl_fst ..
  inl_snd := by
    rw [e.program.arrow_comp (go_inl d b) (go_snd d b)]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    exact MX.ext fun _ _ => Mat.inl_snd ..
  inr_fst := by
    rw [e.program.arrow_comp (go_inr d b) (go_fst d b)]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    exact MX.ext fun _ _ => Mat.inr_fst ..
  inr_snd := by
    rw [e.program.arrow_comp (go_inr d b) (go_snd d b), ← Program.arrow_id]
    refine congrArg _ ?_
    exact MX.ext fun _ _ => Mat.inr_snd ..

lemma total :
    (cone d b).fst ≫ (cone d b).inl + (cone d b).snd ≫ (cone d b).inr = 𝟙 _ := by
  dsimp only [cone]
  rw [e.program.arrow_comp (go_fst d b) (go_inl d b),
    e.program.arrow_comp (go_snd d b) (go_inr d b),
    ← map_add, ← Program.arrow_id]
  refine congrArg _ (MX.ext fun _ _ => Mat.plus_total ..)

def bilim : (cone d b).IsBilimit :=
  isBinaryBilimitOfTotal _ (total d b)

def split {C : Type*} [Category* C] [Preadditive C]
    (F : e.Packet ⥤ C) [F.Additive] [HasBinaryBiproduct (F.obj p) (F.obj q)] :
    F.obj (plus d) ≅ F.obj p ⊞ F.obj q :=
  let c := cone d b
  let h := isBinaryBilimitOfTotal (F.mapBinaryBicone c) (by
    change F.map c.fst ≫ F.map c.inl + F.map c.snd ≫ F.map c.inr = 𝟙 (F.obj c.pt)
    rw [← F.map_comp, ← F.map_comp, ← F.map_add,total,F.map_id])
  h.isLimit.conePointUniqueUpToIso (BinaryBiproduct.isBilimit _ _).isLimit

lemma iso_inl {C : Type*} [Category* C] [Preadditive C]
    (F : e.Packet ⥤ C) [F.Additive] (z : IsZero (F.obj q)) :
    IsIso (F.map (cone d b).inl) := by
  let c := cone d b
  refine ⟨F.map c.fst, ?_, ?_⟩
  · rw [← F.map_comp, c.inl_fst, F.map_id]
  · have h := congrArg F.map (total d b)
    change F.map (c.fst ≫ c.inl + c.snd ≫ c.inr) = _ at h
    rw [F.map_add, F.map_comp, F.map_comp, F.map_id, z.eq_of_src (F.map c.inr) 0,
      comp_zero, add_zero] at h
    exact h

end Plus

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
