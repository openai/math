module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rope.RopeForm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.House
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Landing bridges for calm ropes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith}
variable [Serre.Available.{0}] {X Y : Raw U R}

variable {T L : Arith} {s : Map T L} (l : ALim U (fun _ => R) s)

namespace Rope

structure Lands (x : Rope X) (a : Boat l X)
    (b : Bridge l.pass x.B a.B) : Prop where
  calm : x.Calm
  raw : b.raw.via a.e = calm.stable.raw l

variable {x : Rope X} {y : Rope Y}

theorem Calm.exists_boat (h : x.Calm) : ∃ a : Boat l X, a.form = h.form l :=
  ⟨⟨l.bundle h.ui, (l.iso h.ui).trans (h.stable.raw l).iso⟩, rfl⟩

variable {l}

theorem Calm.bridge (h : x.Calm) (a : Boat l X) (e : a.form = h.form l) :
    ∃ b, x.Lands l a b := by
  have ha : ((h.stable.raw l).via a.e.symm).form h.ui = s.form a.B.form := by
    rw [Arith.Raw.via_form_iff, AddMap.form_bundle, IsoA.symm_symm]
    exact e.symm
  obtain ⟨b, hb⟩ := Arith.Raw.exists_bridge _ _ ha
  refine ⟨b, h, ?_⟩
  rw [hb, Arith.Raw.via_via, IsoA.symm_trans_self, Arith.Raw.via_refl]

namespace Lands

variable {a : Boat l X} {c : Boat l Y} {b : Bridge l.pass x.B a.B} {d : Bridge l.pass y.B c.B}
variable (h : x.Lands l a b)

theorem form : a.form = h.calm.form l := by
  unfold Calm.form
  erw [← h.raw, Arith.Raw.via_form, Arith.Raw.bridge, AddMap.form_bundle]
  rfl

include h

theorem cut (p : x.Cuts) (q) : b.Cut p q ↔ a.Covers (x.cut p) q := by
  rw [Bridge.cut_iff_raw, Boat.Covers, ← h.calm.stable.raw_cut, ← h.raw, Arith.Raw.via_cut,
    eq_comm (a := a.e.hom.push _)]
  exact a.e.sub.injective.eq_iff.symm

theorem plus (k : y.Lands l c d) : (x.plus y).Lands l (a.plus c) (b.bip d) := by
  refine ⟨h.calm.plus k.calm l.closed, ?_⟩
  conv_lhs => rw [Bridge.bip_raw, Arith.Raw.via_via]
  conv_rhs =>
    erw [h.calm.stable.raw_plus _ k.calm.stable]
    rw [← h.raw, ← k.raw, ← Arith.Raw.via_bip, Arith.Raw.via_via]
  dsimp only [Boat.plus]
  rw [← IsoA.trans_assoc, IsoA.symm_trans_self, IsoA.refl_trans]

theorem tensor (k : y.Lands l c d) : (x.tensor y).Lands l (a.tensor c) (b.tensor d) := by
  refine ⟨h.calm.tensor k.calm l.closed, ?_⟩
  conv_lhs => rw [Bridge.tensor_raw, Arith.Raw.via_via]
  conv_rhs =>
    erw [h.calm.stable.raw_tensor _ k.calm.stable]
    rw [← h.raw, ← k.raw, ← Arith.Raw.via_tensor, Arith.Raw.via_via]
  dsimp only [Boat.tensor]
  rw [← IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.refl_trans]

theorem recover {p K q} (w : x.Wins p K) (e : a.Covers K q) (r : a.B.Rational q) :
    b.Recover p q := by
  refine ⟨(h.cut ..).mpr (w.eq.symm ▸ e), r, ?_⟩
  have := l.reg.coherent
  have := l.reg_wide.coherent
  have z : x.d K = a.B.d q := by
    rw [← h.calm.degree l, ← h.form, Boat.form, ← e, Form.d_reframe_push, Bundle.d_form]
    exact l.strong.d ..
  exact z ▸ w.tendsto

theorem lifts (k : y.Lands l c d)
    {u : ∀ i, RelA (x.B i).gen (y.B i).gen} {f g}
    (w : (x.plus y).Wins (fun i => (u i).sb) (Mor.graph f))
    (t : a.Threads c f g) : b.Lifts d u g := by
  refine ⟨(h.plus k).recover w ?_ (a.B.rat_map c.B g)⟩
  unfold Boat.Covers
  dsimp only [Boat.plus]
  rw [IsoA.trans_hom, IsoA.trans_hom, Mor.seq_push, Mor.seq_push, AF.sub_graph]
  apply (l.under.bipIso X Y).sub.injective
  change (l.under.bipIso _ _).hom.push _ = (l.under.bipIso _ _).hom.push _
  rw [← Mor.seq_push, IsoA.symm_hom, IsoA.inv_hom, Mor.aid_push, AF.sub_graph,
    ← RelA.sb_asRel, ← RelA.sb_asRel]
  exact (RelA.Square.asRel t).sb

end Lands
end Rope

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
