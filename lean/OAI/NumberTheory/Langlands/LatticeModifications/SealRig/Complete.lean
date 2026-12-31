module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Cuts
public import OAI.NumberTheory.Langlands.Price.SeqMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Spire

/-! # Reflection of summit tiles -/

open Filter Topology

variable {S T : DGCat.{0}} [Stable S] [Stable T]
  {p : Enh S T} {P : Price S.triCat} {Q : Price T.triCat}

lemma bounded (d : P.Display Q p.h) {X : ℕ → S.Obj} :
    Q.Bounded (fun i => p.h.obj (X i)) ↔ P.Bounded X := by
  simp only [Price.Bounded,Cuts.Ioc,d.high_iff,d.low_iff]

lemma seq_iff (d : P.Display Q p.h) (x : Diag seq S) :
    Q.SeqSummit (p.comp x) ↔ P.SeqSummit x := by
  have e (i) : Q.cost ((p.comp x).step i) = P.cost (x.step i) := by
    rw [DGCat.Obj.comp_step,d.cost]
  exact ⟨fun h => ⟨(bounded d).mp h.bounded,h.summable.congr e⟩,
    fun h => ⟨(bounded d).mpr h.bounded,h.summable.congr fun i => (e i).symm⟩⟩

lemma twr_iff (d : P.Display Q p.h) (x : Diag twr S) :
    Q.TwrSummit (p.comp x) ↔ P.TwrSummit x := by
  have e (i) : Q.cost ((p.comp x).back i) = P.cost (x.back i) := by
    rw [DGCat.Obj.comp_back,d.cost]
  exact ⟨fun h => ⟨(bounded d).mp h.bounded,h.summable.congr e⟩,
    fun h => ⟨(bounded d).mpr h.bounded,h.summable.congr fun i => (e i).symm⟩⟩

lemma costV {K : Shape} (d : P.Display Q p.h) {x y : Diag K S} (f : x ⟶ y) (i : K.Obj) :
    Q.cost (atV ((p.post K).h.map f) i) = P.cost (atV f i) := by
  rw [atV_post_enh,d.cost]

lemma up_reflect (d : P.Display Q p.h) (b : Q.DirectComplete)
    {x : Diag arrow (seq ⤇ S)} (h : Up Q ((p.post seq).comp x)) :
    P.SeqSummit (x.ob false) ∧ P.SeqConv x.arr := by
  have g := (seq_iff d _).mp h.1
  have c := (Price.SeqSummit.conv_iff h.1 b).mpr h.2
  rw [arr_comp] at c
  refine ⟨g,?_,g.bounded,?_⟩
  · have := d.reflectsIsomorphisms
    have i : seq.IsConst (p.comp (x.ob true)) := c.isConst
    intro n
    have : IsIso (p.h.map ((x.ob true).step n)) := by rw [← DGCat.Obj.comp_step]; exact i n
    exact isIso_of_reflects_iso _ p.h
  · exact c.error.congr' (Eventually.of_forall (costV d x.arr))

lemma down_reflect (d : P.Display Q p.h) (b : Q.InverseComplete)
    {x : Diag arrow (twr ⤇ S)} (h : Down Q ((p.post twr).comp x)) :
    P.TwrSummit (x.ob true) ∧ P.TwrConv x.arr := by
  have g := (twr_iff d _).mp h.1
  have c := (Price.TwrSummit.conv_iff h.1 b).mpr h.2
  rw [arr_comp] at c
  refine ⟨g,?_,g.bounded,?_⟩
  · have := d.reflectsIsomorphisms
    have i : twr.IsConst (p.comp (x.ob false)) := c.isConst
    intro n
    have : IsIso (p.h.map ((x.ob false).back n)) := by rw [← DGCat.Obj.comp_back]; exact i n
    exact isIso_of_reflects_iso _ p.h
  · exact c.error.congr' (Eventually.of_forall (costV d x.arr))

end Spire

section Fetch

variable {S T : DGCat.{0}} {p : Enh S T}

lemma fetch (G : Graph) (b i : Bool) (P : Diag arrow (G.shape ⤇ T) → Prop)
    (h : ReadyAt p (Tip.along G b i) (fun y => P ((Tip.read G b T).obj y)))
    (x : Diag G.shape S) :
    ∃ a, Nonempty (a ≅ x) ∧ ∀ y, P y → Tip.Const G (y.ob b) → y.ob i = p.comp a →
      ∃ z, z.ob i = a ∧ P ((p.post G.shape).comp z) := by
  obtain ⟨a,e,u⟩ := h x
  refine ⟨a,e,?_⟩
  intro y hy cy k
  obtain ⟨w,rfl⟩ := Tip.realize G b y cy
  obtain ⟨v,hv,d⟩ := u w hy ((Tip.side_read G b i w).trans k)
  exact ⟨_,(Tip.side_read G b i v).symm.trans hv,by rw [← Tip.read_comp]; exact d⟩

lemma const_seq (x : Diag seq S) : Tip.Const seqGraph x ↔ seq.IsConst x :=
  ⟨fun h i => h (SeqEdge.gen i), by rintro h _ _ ⟨_⟩; exact h _⟩

lemma const_twr (x : Diag twr S) : Tip.Const twrGraph x ↔ twr.IsConst x :=
  ⟨fun h i => h (TwrEdge.gen i), by rintro h _ _ ⟨_⟩; exact h _⟩

end Fetch

section Complete

/-! # Completion by lifting summit cocones -/

variable {S T : DGCat.{0}} [Stable S] [Stable T]
  {p : Enh S T} {P : Price S.triCat}
  {I : Type} {Q : I → Price T.triCat} {i : I}

lemma has_up (b : P.DirectComplete) {x : Diag seq S} (h : P.SeqSummit x) :
    ∃ y, Up P y ∧ y.ob false = x := by
  obtain ⟨z,f,c⟩ := b.seqConv h
  exact ⟨arrow.mk f, ⟨h,by rw [arrow.mk_arr]; exact c.isColim b⟩,rfl⟩

lemma complete_up (d : P.Display (Q i) p.h) (b : (Q i).DirectComplete)
    (h : ReadyAt p (Tip.along seqGraph true false)
      (fun y => ∃ j, Up (Q j) ((Tip.read seqGraph true T).obj y))) :
    P.DirectComplete := by
  apply Price.directComplete_iff_seq.mpr
  intro x s
  obtain ⟨a,⟨e⟩,u⟩ := fetch seqGraph true false (fun z => ∃ j, Up (Q j) z) h x
  have sa := (seq_iff d a).mpr (Price.SeqSummit.iso s e.symm)
  obtain ⟨y,hy,k⟩ := has_up b sa
  obtain ⟨z,rfl,_,hz⟩ := u y ⟨_,hy⟩ ((const_seq _).mpr hy.2.isConst) k
  have g := (up_reflect d b (x := z) ⟨sa,hz.2⟩).2
  exact ⟨_,e.inv ≫ z.arr,g.iso e (.refl _) (by simp)⟩

lemma has_down (b : P.InverseComplete) {x : Diag twr S} (h : P.TwrSummit x) :
    ∃ y, Down P y ∧ y.ob true = x := by
  obtain ⟨z,f,c⟩ := b.twrConv h
  exact ⟨arrow.mk f, ⟨h,by rw [arrow.mk_arr]; exact c.isLim b⟩,rfl⟩

lemma complete_down (d : P.Display (Q i) p.h) (b : (Q i).InverseComplete)
    (h : ReadyAt p (Tip.along twrGraph false true)
      (fun y => ∃ j, Down (Q j) ((Tip.read twrGraph false T).obj y))) :
    P.InverseComplete := by
  apply Price.inverseComplete_iff_twr.mpr
  intro x s
  obtain ⟨a,⟨e⟩,u⟩ := fetch twrGraph false true (fun z => ∃ j, Down (Q j) z) h x
  have sa := (twr_iff d a).mpr (Price.TwrSummit.iso s e.symm)
  obtain ⟨y,hy,k⟩ := has_down b sa
  obtain ⟨z,rfl,_,hz⟩ := u y ⟨_,hy⟩ ((const_twr _).mpr hy.2.isConst) k
  have g := (down_reflect d b (x := z) ⟨sa,hz.2⟩).2
  exact ⟨_,z.arr ≫ e.hom,g.iso (.refl _) e (by simp)⟩

theorem Furnish.complete {B : SealBase} {m} {q : Enh S B.T} (h : Furnish B m q)
    (i : B.I) (d : P.Display (B.price i) q.h)
    (c : m.Complete (B.price i)) : m.Complete P where
  direct a := complete_up (Q := B.price) d (c.direct a) (h (.up a))
  inverse a := complete_down (Q := B.price) d (c.inverse a) (h (.down a))

end Complete

section Reflect

variable {S T : DGCat.{0}} [Stable S] [Stable T] {p : Enh S T}
  {I : Type} {P : I → Price S.triCat} {Q : I → Price T.triCat} {m : Seal.Mode}

/-- In a seal, an allowed tile after testing is allowed in the seal. -/
theorem allow_reflect (d : ∀ i, (P i).Display (Q i) p.h)
    (b : ∀ i, m.Complete (P i)) (c : ∀ i, m.Complete (Q i))
    (t : Tile I m) (y : Diag t.cell S) : Allow Q t (p.comp y) → Allow P t y := by
  cases t with
  | mark => exact id
  | cut i _ => exact cut_reflect (d i)
  | up a =>
    rw [Allow,Allow,Tip.read_comp]
    rintro ⟨i,h⟩
    obtain ⟨s,k⟩ := up_reflect (d i) ((c i).direct a) h
    exact ⟨i,s,k.isColim ((b i).direct a)⟩
  | down a =>
    rw [Allow,Allow,Tip.read_comp]
    rintro ⟨i,h⟩
    obtain ⟨s,k⟩ := down_reflect (d i) ((c i).inverse a) h
    exact ⟨i,s,k.isLim ((b i).inverse a)⟩

end Reflect

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
