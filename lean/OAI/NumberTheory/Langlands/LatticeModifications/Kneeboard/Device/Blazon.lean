module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device.JointSum
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Cost

/-!
# Blazons and stable endpoint linking
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device

open _root_.CategoryTheory Limits DG DGCat


variable {E : DGCat.{0}} [Stable E] {D : Device E}

def Assembles (U V : Tariff E) (k : ℕ) (x : D.Cell) : Prop :=
  ∃ (l : D.Cell) (i : l.X ⟶ x.X), Joint l x i ∧ U.pays k l.X ∧ V.Cost k i

def Blazon (U V : Tariff E) (k : ℕ) (x : D.Cell) : Prop :=
  Assembles U V k x ∧ Assembles V U k x

variable {U V : Tariff E} {k : ℕ} {x y z w : D.Cell}

lemma Assembles.like (h : Assembles U V k x) (h' : Like x y) : Assembles U V k y := by
  obtain ⟨l, i, hi, p, c⟩ := h
  obtain ⟨e, he⟩ := h'
  exact ⟨l, _, hi.comp he, p, c.then_iso e⟩

lemma Assembles.post (h : Assembles U V k x) (n : ℤ) : Assembles U V k (x.post n) := by
  obtain ⟨l, i, hi, p, c⟩ := h
  exact ⟨l.post n, _, hi.post n, (U.shift ..).mpr p, c.shift n⟩

lemma Assembles.pair (h : Assembles U V k x) (h' : Assembles U V k y) :
    Assembles U V k (x.pair y) := by
  obtain ⟨l, i, hi, p, c⟩ := h
  obtain ⟨l', i', hi', p', c'⟩ := h'
  exact ⟨l.pair l', _, hi.map hi', U.sum p p', c.map c'⟩

lemma assembles_dual :
    Assembles U V k x ↔
    ∃ (r : D.Cell) (j : x.X ⟶ r.X), Joint x r j ∧ V.pays k r.X ∧ U.Cost k j := by
  constructor
  · rintro ⟨l, i, hi, p, c⟩
    obtain ⟨r, j, t, hj⟩ := hi.cone
    exact ⟨r, j, hj, c t, (U.via_fiber t).mpr p⟩
  · rintro ⟨r, j, hj, p, c⟩
    obtain ⟨l, i, t, hi⟩ := hj.fiber
    exact ⟨l, i, hi, c.fiber t, V.via t p⟩

/-- Subtraction: choose opposite orders in the two assemblies. -/
lemma Assembles.cancel (h : Assembles U V k (x.pair y)) (h' : Assembles V U k y) :
    Assembles U V (k+k) x := by
  obtain ⟨l, i, hi, p, c⟩ := h
  obtain ⟨l', j, hj, p', c'⟩ := assembles_dual.mp h'
  obtain ⟨r, f, t, hf⟩ := (hi.comp ((Joint.id x).map hj)).cone
  refine assembles_dual.mpr ⟨r, _, (joint_inl x l').comp hf, ?_, ?_⟩
  · exact (c.comp (V.cost_id.map c')) t
  · exact (U.cost_inl p').comp ((U.via_fiber t).mpr p)

lemma Blazon.like (h : Blazon U V k x) (h' : Like x y) : Blazon U V k y :=
  ⟨h.1.like h', h.2.like h'⟩

lemma Blazon.post (h : Blazon U V k x) (n : ℤ) : Blazon U V k (x.post n) :=
  ⟨h.1.post n, h.2.post n⟩

lemma Blazon.pair (h : Blazon U V k x) (h' : Blazon U V k y) : Blazon U V k (x.pair y) :=
  ⟨h.1.pair h'.1, h.2.pair h'.2⟩

lemma Blazon.cancel (h : Blazon U V k (x.pair y)) (h' : Blazon U V k y) :
    Blazon U V (k+k) x :=
  ⟨h.1.cancel h'.2, h.2.cancel h'.1⟩

lemma Blazon.span (h : Blazon U V k x) :
    ∃ (j l r : D.Cell) (i : j.X ⟶ l.X ⊞ r.X) (p : l.X ⊞ r.X ⟶ x.X),
      Joint j (l.pair r) i ∧ E.Tri i p ∧
      U.pays k l.X ∧ V.pays k r.X ∧ U.pays (k+k) j.X ∧ V.pays (k+k) j.X := by
  obtain ⟨l, f, hf, pf, cf⟩ := h.1
  obtain ⟨r, g, hg, pg, cg⟩ := h.2
  obtain ⟨j, i, t, hi⟩ := (hf.desc hg).fiber
  refine ⟨j, l, r, i, _, hi, t, pf, pg, (U.via_fiber t).mp ?_, (V.via_fiber t).mp ?_⟩
  · exact (U.cost_inr pf).cancel (by simpa using cg)
  · exact (V.cost_inl pg).cancel (by simpa using cf)

def Partners (U V : Tariff E) (k : ℕ) (x y : D.Cell) : Prop :=
  ∃ o, Blazon U V k o ∧ Blazon U V k (x.pair (o.pair y))

lemma Partners.post (h : Partners U V k x y) (n : ℤ) :
    Partners U V k (x.post n) (y.post n) := by
  obtain ⟨o, ho, h⟩ := h
  refine ⟨_, ho.post n, (h.post n).like ?_⟩
  exact (Like.post_pair ..).trans ((Like.refl _).pair (Like.post_pair ..))

lemma Partners.cancel (h : Partners U V k x y) : Blazon U V (k+k) (x.pair y) := by
  obtain ⟨o, ho, h⟩ := h
  exact ((h.like ((Like.refl x).pair (Like.comm o y))).like (Like.assoc x y o).symm).cancel ho

lemma Blazon.partners (h : Blazon U V k (x.pair y)) : Partners U V k x y := by
  refine ⟨_, h, ?_⟩
  exact ((h.pair h).like (Like.assoc ..)).like ((Like.refl x).pair (Like.comm ..))

lemma Partners.step (h : Partners U V k x y)
    (hyz : Blazon U V k (y.pair z)) (hzw : Blazon U V k (z.pair w)) :
    Partners U V k x w := by
  obtain ⟨o, ho, h⟩ := h
  refine ⟨_, ho.pair hyz, ?_⟩
  -- (x+(o+y))+(z+w) → x+((o+(y+z))+w)
  refine ((h.pair hzw).like (Like.assoc ..)).like ((Like.refl x).pair ?_)
  exact (Like.assoc ..).symm.trans ((Like.assoc ..).pair (Like.refl w))

lemma Partners.lap (h : Partners U V k x y)
    (hyz : Blazon U V k ((y.post 1).pair z)) (hzw : Blazon U V k ((z.post 1).pair w)) :
    Partners U V k ((x.post 1).post 1) w :=
  ((h.post 1).post 1).step ((hyz.post 1).like (Like.post_pair ..)) hzw

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
