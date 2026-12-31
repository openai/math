module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
public import OAI.NumberTheory.Langlands.SSQMap
public import OAI.NumberTheory.Langlands.SSQIso

/-! # Strict presentations through based maps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ

open scoped Ac

variable {R S : Arith} {W : Ac}
variable {F : AF W R.B} {G : AF W S.B}
variable {C C' : W} {X Y : R.Bundle}
variable (q : SSQ (F.bundle C) X)
variable (m : BasedAddMap F G)

def based : SSQ (G.bundle C) (m.bundle X) :=
  (q.map m.toAddMap).via _ (m.ciso C).symm

lemma based_pull (u : X.Cut) :
    (q.based m).gen.pull (m.g.sub u) = m.cut (q.gen.pull u) := by
  rw [based, via_pull, map_pull, BasedAddMap.cut, (m.giso C).push_eq_pull]
  rfl

lemma based_hi : (q.based m).gen.hi = m.cut q.gen.hi := by
  rw [based, Sq.hi, via_pull, Sq.pull_top, map_hi,
    BasedAddMap.cut, (m.giso C).push_eq_pull]
  rfl

lemma based_lo : (q.based m).gen.lo = m.cut q.gen.lo := by
  rw [based, Sq.lo, via_pull, Sq.pull_bot, map_lo,
    BasedAddMap.cut, (m.giso C).push_eq_pull]
  rfl

lemma based_iso :
    (q.map m.toAddMap).obj.IsoSquare (q.based m).obj (m.ciso C) (.refl _) :=
  ((q.map m.toAddMap).via_iso _ (m.ciso C).symm).symm

variable {q} {r : SSQ (F.bundle C') Y}

lemma _root_.OAI.NumberTheory.Langlands.Sq.Square.based {f : Mor C C'} {g}
    (h : q.obj.Square r.obj (R.obj.map (F.map f)) g) :
    (q.based m).obj.Square (r.based m).obj (S.obj.map (G.map f)) (m.c.map g) := by
  apply (h.map m.toAddMap).via
  exact m.iso.symm.natural f

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap.cut_pull (f : Mor C C') (p) :
    m.cut ((R.gen.map (F.map f)).pull p) = (S.gen.map (G.map f)).pull (m.cut p) := by
  have h : (m.giso C).inv ≫ₐ m.g.map (R.gen.map (F.map f)) =
      S.gen.map (G.map f) ≫ₐ (m.giso C').inv := by
    have e : m.g.map (R.gen.map (F.map f)) = S.gen.map (m.bundleAF.map (F.map f)) :=
      (m.bundle_map _ _ (R.obj.map (F.map f))).symm
    rw [e]
    exact (((m.iso.symm.post S.gen).natural f)).symm
  rw [BasedAddMap.cut, BasedAddMap.cut, m.exactG.sub_pull,
    IsoA.push_eq_pull, IsoA.push_eq_pull, ← Mor.seq_pull, ← Mor.seq_pull, h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ
