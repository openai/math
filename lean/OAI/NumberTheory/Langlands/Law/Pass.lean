module

public import OAI.NumberTheory.Langlands.Law.Mark
public import OAI.NumberTheory.Langlands.Law.Binder

/-!
# PP implication gives stable interpolation on a block
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law
namespace Pass

open CategoryTheory.Langlands

open scoped Ac
variable {C A : Ac.{0}} [Tensor A]
variable {x : C} {k : A} (F G : AF C A)
variable (p : Mor k (F x)) (q : Mor (G x) k)

def graph : Mor (G x) ((F.bipTwo G) x) :=
  bip.lift (q ≫ₐ p) (aid _)

omit [Tensor A] in
theorem graph_fst :
    graph F G p q ≫ₐ (Duo.fst F G).app x = q ≫ₐ p :=
  bip.lift_fst ..

def proj : AT (mark _ (graph F G p q)) (mark F p) :=
  mark.push q (Duo.fst F G) (graph_fst ..)

variable {F G p q} [Abel A]

theorem swapEl {X Y a b : A} (f : Mor X Y) (g : Mor a b) (u) :
    (f ▷ₐ b) ((X ◁ₐ g) u) = (Y ◁ₐ g) ((f ▷ₐ a) u) := by
  rw [← Mor.seq_apply,← Mor.seq_apply,wl_seq_wr,wr_seq_wl]

variable [Measured A] [TensorMeasured A]

theorem preimage {a b : A} (h : Pass F G p q) (V : Binder (packet x a))
    (f : Mor a b) {u} (hu : (k ◁ₐ f) u = 0) (hv : (p ▷ₐ a) u ∈ V.on F) :
    ∃ w ∈ V.on G, (q ▷ₐ a) w = u ∧ (G x ◁ₐ f) w = 0 := by
  let i := f.ker.incl
  have e (X : A) : ExactA (X ◁ₐ i) (X ◁ₐ f) := (tLeft_exact X).map_exact f.exact_ker
  obtain ⟨z,rfl⟩ : u ∈ (k ◁ₐ i).range := (e k).range.symm ▸ hu
  have r := h (V.pullWire i)
  rw [V.pullWire_on,V.pullWire_on] at r
  rw [swapEl] at hv
  obtain ⟨w,hw,eq⟩ := r (show z ∈ _ from hv)
  refine ⟨_,hw,by rw [swapEl,eq],?_⟩
  rw [← Mor.mem_ker,← (e _).range]
  exact ⟨_,rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
omit [Measured A] [TensorMeasured A] in
private theorem solution {y z : bx C A} {a : A}
    (h : Mor (packet x a) z) (g : Mor y z)
    (w : El (G x ⊗ₒ a)) (v : El (spin F y))
    (hv : (spin F).map h ((p ▷ₐ a) ((q ▷ₐ a) w)) + (spin F).map g v = 0)
    (hw : (spin G).map h w ∈ ((spin G).map g).range) :
    ∃ r, (spin (F.bipTwo G)).map h ((graph F G p q ▷ₐ a) w) + (spin (F.bipTwo G)).map g r = 0 ∧
      (spin.lift (Duo.fst F G)).app y r = v := by
  let i := spin.lift (Duo.inl F G)
  let j := spin.lift (Duo.inr F G)
  let u := spin.lift (Duo.fst F G)
  obtain ⟨v',hv'⟩ := hw
  refine ⟨i.app y v - j.app y v',?_,?_⟩
  · let ww := (p ▷ₐ a) ((q ▷ₐ a) w)
    have hgraph : (graph F G p q ▷ₐ a) w =
        i.app (packet x a) ww + j.app (packet x a) w := by
      have e : bip.lift (q ≫ₐ p) (aid _) ▷ₐ a =
          (q ▷ₐ a ≫ₐ p ▷ₐ a ≫ₐ bip.inl ▷ₐ a) + bip.inr ▷ₐ a := by
        rw [bip.lift,Mor.aid_seq,Mor.seq_assoc,← wr_seq,← wr_seq]
        exact (tRight a).map_add ..
      unfold graph
      erw [e,Mor.add_apply,Mor.seq_apply,Mor.seq_apply]
      rfl
    erw [hgraph,Mor.map_add,Mor.map_sub]
    rw [← Mor.seq_apply, ← i.natural, Mor.seq_apply]
    rw [← Mor.seq_apply (j.app _) ((spin _).map h), ← j.natural, Mor.seq_apply]
    rw [← Mor.seq_apply (i.app _) ((spin _).map g), ← i.natural, Mor.seq_apply]
    rw [← Mor.seq_apply (j.app _) ((spin _).map g), ← j.natural, Mor.seq_apply,hv']
    have vt : (spin F).map h ww + (spin F).map g v = 0 := hv
    rw [← add_sub_assoc,add_right_comm,← Mor.map_add,vt,Mor.map_zero,zero_add,sub_self]
  · have hi : i.seq u = .id _ := by
      unfold i u
      rw [← spin.lift_seq,← spin.lift_id]
      exact congrArg _ (AT.ext fun _ => bip.inl_fst ..)
    have hj : j.seq u = 0 := by
      unfold j u
      rw [← spin.lift_seq,← spin.lift_zero]
      exact congrArg _ (AT.ext fun _ => bip.inr_fst ..)
    change u.app y _ = _
    rw [Mor.map_sub,← Mor.seq_apply,← Mor.seq_apply,← AT.seq_app,hi,← AT.seq_app,hj]
    simp

theorem ontoTests (h : Pass F G p q) : OntoTests (proj F G p q) := by
  refine mark.onto (graph_fst ..) ?_
  intro s v hv
  let V : Binder (packet x s.a) := ⟨_,_,s.h,s.g⟩
  obtain ⟨h0,h1⟩ := (tri.ker_iff ..).mp hv
  erw [Mor.seq_apply] at h1
  have h2 : (p ▷ₐ s.a) (bip.fst.act v) ∈ V.on F :=
    ⟨- (bip.snd.act v),
      (Mor.map_neg ..).trans (eq_neg_of_add_eq_zero_left h1).symm⟩
  obtain ⟨w,hw,ew,fw⟩ := h.preimage V s.f h0 h2
  erw [← ew] at h1
  obtain ⟨r,hr,er⟩ := solution s.h s.g w _ h1 hw
  refine ⟨bip.pair w r,(tri.ker_iff ..).mpr ?_,?_⟩
  · erw [bip.fst_pair,bip.snd_pair,Mor.seq_apply]
    exact ⟨fw,hr⟩
  · erw [bip.map_apply,bip.fst_pair,bip.snd_pair,ew,er,bip.pair_eta]

omit [Abel A] [Measured A] [TensorMeasured A] in
theorem at_wire {B : Ac.{0}} (j : AF A B) (h : Sectioned ((proj F G p q).post j))
    (a : A) :
    ∃ u : AT ((amp F a).seq j) ((amp G a).seq j),
      j.map (p ▷ₐ a) ≫ₐ u.app x ≫ₐ j.map (q ▷ₐ a) = aid _ := by
  obtain ⟨s,hs⟩ := h
  let y := berth A x
  let v : AT ((amp F a).seq j) ((amp (F.bipTwo G) a).seq j) :=
    s.pre (((BoxAc.box C A).right a).seq (Gate.R y))
  refine ⟨v.seq (((Duo.snd F G).post (tRight a)).post j),?_⟩
  let l : Mor (j (k ⊗ₒ a)) (j (G x ⊗ₒ a)) := s.app (Gate.L y a)
  have r : j.map (p ▷ₐ a) ≫ₐ v.app x = l ≫ₐ j.map (graph F G p q ▷ₐ a) :=
    s.natural (Gate.edge y a)
  change j.map _ ≫ₐ (v.app x ≫ₐ j.map (bip.snd ▷ₐ a)) ≫ₐ _ = _
  have e : graph F G p q ≫ₐ bip.snd = aid _ := bip.lift_snd ..
  erw [Mor.seq_assoc, ← Mor.seq_assoc _ (v.app x),r,Mor.seq_assoc,
    ← Mor.seq_assoc (j.map (graph _ _ _ _ ▷ₐ a)), ← j.map_seq, ← wr_seq,
    e,tMap_aid,j.map_aid,Mor.aid_seq]
  exact hs _

omit [Abel A] [Measured A] [TensorMeasured A] in
theorem retrieve {B : Ac.{0}} (j : AF A B) (h : Sectioned ((proj F G p q).post j)) :
    ∃ u : AT (F.seq j) (G.seq j),
      j.map p ≫ₐ u.app x ≫ₐ j.map q = aid _ := by
  obtain ⟨u,r⟩ := at_wire j h (tUnit A)
  refine ⟨(((amp.unit F).post j).inv.seq u).seq ((amp.unit G).post j).hom, ?_⟩
  apply (j.map_isIso (tRUnit k).hom_isIso).cancel_left.mp
  change j.map _ ≫ₐ j.map p ≫ₐ
    ((j.map (tRUnit _).inv ≫ₐ u.app x) ≫ₐ j.map (tRUnit _).hom) ≫ₐ j.map q = _
  simp only [Mor.seq_assoc]
  erw [← Mor.seq_assoc, ← j.map_seq, ← tRUnit_nat,j.map_seq,Mor.seq_assoc,
    ← Mor.seq_assoc (j.map (tRUnit _).hom), ← j.map_seq, IsoA.hom_inv,
    j.map_aid,Mor.aid_seq,← j.map_seq (tRUnit _).hom, ← tRUnit_nat,
    j.map_seq, ← Mor.seq_assoc (u.app x), ← Mor.seq_assoc, r,Mor.aid_seq,Mor.seq_aid]

variable [QLinear A] [AllLengths A]
variable [Serre.Available.{0}] [ComparisonAPI]

theorem realize (hs : HasSeed A) (h : Pass F G p q) :
    ∃ (I : Type) (U : UFrame I) (W : Step U A)
      (t : AT (F.seq (via U W)) (G.seq (via U W))),
      len _ W = 1 ∧ (via U W).map p ≫ₐ t.app x ≫ₐ (via U W).map q = aid _ := by
  obtain ⟨I,U,W,b,z⟩ := h.ontoTests.stable hs
  obtain ⟨u,r⟩ := retrieve (via U W) z
  exact ⟨I,U,W,u,b,r⟩

end Pass
end OAI.NumberTheory.Langlands.Law
