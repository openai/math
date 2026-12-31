module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.ChartAgreement
import OAI.NumberTheory.Langlands.ChartTransport
import OAI.NumberTheory.Langlands.MeterBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Weave.Entwine
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# The chart law; in particular ordinary mill via quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

namespace Chart.Quotient

variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {m : Mill K Badge} {G : TFun K N} {g : Chart m G} {S : Badges}

private def Onto {A B : N} (f : Mor A B) := ∃ r, r ≫ₐ f = aid _

open TFun

private lemma eqn {A B : K} {X Y : N}
    {p : Mor (G A) X} {q : Mor (G B) Y}
    {u v : Mor A B} {u' v' : Mor X Y} (h : Onto p)
    (l : G.Matches p q u u') (r : G.Matches p q v v') (e : u = v) : u' = v' := by
  obtain ⟨t,ht⟩ := h
  rw [← Mor.aid_seq u', ← Mor.aid_seq v', ← ht, Mor.seq_assoc, Mor.seq_assoc,
    ← l.eq, ← r.eq, e]

private lemma Onto.pair {A B : K} {X Y : N} {p : Mor (G A) X} {q : Mor (G B) Y}
    (h : Onto p) (k : Onto q) : Onto (G.pairWire p q) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a ⊗ₐ b ≫ₐ (G.mul ..).hom, ?_⟩
  rw [pairWire, Mor.seq_assoc, IsoA.hom_inv_seq, tMap_seq_tMap, ha,hb]
  strings

private lemma ordinary (q : g.Quotient S) (v : m.b.Valid S) :
    g.book.Valid S := by
  have down {A} (s : A ⊆ S) : Onto (g.π A) := ⟨_,q.split s⟩
  have one : Onto G.unit.inv := ⟨G.unit.hom, by simp⟩
  have mul {A B C} (ab : CatWords A B C) (s : C ⊆ S) :
      G.Matches (G.pairWire (g.π A) (g.π B)) (g.π C) (m.b.mul A B C) (g.book.mul A B C) :=
    q.mul_link ab s
  have u : G.Matches G.unit.inv (g.π ∅) m.b.unit g.book.unit := by
    change G.map _ ≫ₐ _ = _ ≫ₐ (G.unit.hom ≫ₐ G.map _) ≫ₐ _
    rw [Mor.seq_assoc G.unit.hom, IsoA.inv_hom_seq]
  refine ⟨(v.map G).unit_iso.seq q.empty, ?_, ?_, ?_, ?_⟩
  · intro A B C D E H ab dc bc ae s
    have sd := dc.left.trans s
    have se := ae.right.trans s
    exact eqn (((down (ab.left.trans sd)).pair (down (ab.right.trans sd))).pair
      (down (dc.right.trans s)))
      (((mul ab sd).wr _).seq (mul dc s))
      ((Matches.assoc ..).seq (((mul bc se).wl _).seq (mul ae s)))
      (v.assoc ab dc bc ae s)
  · intro A B C ab s
    exact eqn ((down (ab.left.trans s)).pair (down (ab.right.trans s))) (mul ab s)
      ((Matches.braid ..).seq (mul ab.symm s)) (v.braid ab s)
  · intro A s
    exact eqn (one.pair (down s)) ((u.wr _).seq (mul (deg_cat (by simp)) s))
      (Matches.lunit ..) (v.lunit s)
  · intro A s
    exact eqn ((down s).pair one) ((u.wl _).seq (mul (deg_cat (by simp)) s))
      (Matches.runit ..) (v.runit s)

theorem valid_mill (q : g.Quotient S) (v : m.Valid S) : g.mill.Valid S := by
  refine ⟨ordinary q v.book,
    ⟨⟨v.rotor.strong.toValid.map G, fun h s =>
      (G.mul ..).hom_isIso.seq (G.map_isIso (v.rotor.strong.mul_iso h s))⟩, ?_⟩⟩
  intro A B C j h s hj
  have onto (X) : Onto (g.link.car X) := ⟨aid _,Mor.aid_seq _⟩
  have mul : G.Matches (G.pairWire (g.link.car A) (g.link.car B)) (g.link.car C)
      (m.r.book.mul A B C) (g.mill.r.book.mul A B C) := by
    change G.map _ ≫ₐ aid _ =
      ((G.mul ..).inv ≫ₐ aid _ ⊗ₐ aid _) ≫ₐ (G.mul ..).hom ≫ₐ G.map _
    strings [G]
  have turn (X) : G.Matches (g.link.car X)
      (G.pairWire (g.link.double j) (g.link.car X)) (m.r.turn X j) (g.mill.r.turn X j) :=
    g.turn X j
  exact eqn ((onto A).pair (onto B)) (mul.seq (turn C))
    (((turn A).wr _).seq ((Matches.assoc ..).seq (mul.wl _))) (v.rotor.link h s hj)

end Chart.Quotient

variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {m : Mill K Badge} {G : TFun K N} {g : Chart m G} {S : Badges}

open Supply

private lemma cycles (v : m.Valid S) (q : g.Quotient S)
    (hs : ∀ c : Cell Badge, c.Fits S → g.Splits c) : g.weave.Cycles S where
  toValid := q.valid_mill v
  split {c} fit := by
    have h := (hs c fit).split
    rw [Slice.proj, Mor.seq_assoc, ← Mor.seq_assoc (g.signed c).up] at h
    exact h
  complex {c} fit := by
    have h := (hs c fit).cycle
    erw [q.test fit, ← Mor.seq_assoc] at h
    exact h

private lemma sharp {p : Cost N} (q : g.Quotient S) (t : p.Meter) :
    g.weave.Sharp p S ↔ g.Sharp S p := by
  refine forall_congr' fun c => forall_congr' fun fit => ?_
  have cost : p.cost (g.test c) = p.cost (g.mill.cell c).d := by
    rw [q.test fit]
    apply le_antisymm (t.cost_seq_r ..)
    have h := t.cost_seq_r (g.col c).up ((g.col c).down ≫ₐ (g.mill.cell c).d)
    erw [← Mor.seq_assoc, q.col fit.sub, Mor.aid_seq] at h
    exact h
  rw [cost]; rfl

theorem chart_law (g : Chart m G) (S : Badges) : ChartLaw g S where
  mill v q := q.valid_mill v
  cycles := cycles
  separates {p} sep q s ind {A B C} ab sub apart := by
    have h : ((m.b.map G).mul A B C).IsIso :=
      (G.mul ..).hom_isIso.seq (G.map_isIso (sep ab sub apart))
    apply Detection.iso s
      (g := (g.base C).up ≫ₐ h.iso.inv ≫ₐ g.π A ⊗ₐ g.π B)
    · erw [Mor.seq_assoc, Mor.seq_assoc, ← q.mul ab sub, h.iso.inv_hom_seq]
      exact q.split sub
    · rw [s.rank_tensor]
      exact (ind A B C ab sub apart).symm
  sharp := sharp
  valid v q hs sep s h :=
    let f := ((sharp q s.toMeter).mpr h).full s (cycles v q hs)
    ⟨q,sep,fun fit => hs _ fit, f.valid, f.separates sep⟩
  map F v := v.map F
  drag e v := v.drag e
  map_firm F _ _ r c t := Chart.map_firm F ⟨t,r,c⟩
  drag_firm := Chart.drag_firm
  reflects _ a b := Chart.Valid.reflects ⟨a,b⟩
  agrees h := h.weave
  agrees_map F h := h.map F
  agrees_drag e h := h.drag e

theorem firm_law (N : Ac.{0}) [Tensor N] (α : Type) [DecidableEq α] : FirmLaw N α where
  sharp t v l h := h.firm t v l

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
