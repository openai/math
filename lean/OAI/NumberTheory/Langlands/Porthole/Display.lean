module

public import OAI.NumberTheory.Langlands.AF.RankGenerates.RealizableGen
public import OAI.NumberTheory.Langlands.WireSys.Tick
public import OAI.NumberTheory.Langlands.Porthole.Read

import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Law.Closed

/-!
# Audibility and displays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Porthole

open CategoryTheory.Langlands

open scoped Ac

open Law

variable {N D : Ac.{0}} [Tensor N] [Abel D] [Measured D] {q : AF N D} (p : Porthole q)

/-- Cylinder realized by an additive right action. -/
structure Display (a : BiAF D N D) where
  exact (Y) : (a.right Y).Exact
  into (X Y) : IsoA (a (q X) Y) (q (X ⊗ₒ Y))
  nat {X Y X' Y'} (f : Mor X X') (g : Mor Y Y') :
    a.map (q.map f) g ≫ₐ (into X' Y').hom =
      (into X Y).hom ≫ₐ q.map ((tensorBi N).map f g)
  image (Y) {X} (s : Sb (q X)) :
    (into X Y).hom.push ((a.right Y).sub s) = p.cyl Y s

namespace Display

variable {p} {a : BiAF D N D} (r : p.Display a)

/-- Shutter tensored on the right. -/
def beam (x : p.sys.cone) (Y : N) :
    Mor (a (p.readCut x) Y) (q (x.1 ⊗ₒ Y)) :=
  (a.right Y).map (p.shutter.app x) ≫ₐ (r.into _ _).hom

lemma beam_monic (x Y) : (r.beam x Y).Monic :=
  ((r.exact Y).map_monic (p.shutter_monic x)).seq (IsoA.hom_monic _)

lemma beam_range (x Y) : (r.beam x Y).range = p.cyl Y (p.tray x) := by
  erw [beam, Mor.range_seq]
  exact r.image Y (p.tray x)

lemma beam_sq {x y X Y} (f : Mor x y) (g : Mor X Y) :
    a.map (p.readCut.map f) g ≫ₐ r.beam y Y = r.beam x X ≫ₐ
      q.map ((tensorBi N).map (p.sys.coneForget.map f) g) := by
  erw [beam, beam, Mor.seq_assoc, ← r.nat, ← Mor.seq_assoc, ← Mor.seq_assoc]
  change (_ ≫ₐ a.map _ (aid _)) ≫ₐ _ = (a.map _ (aid _) ≫ₐ _) ≫ₐ _
  erw [← a.map_seq, ← a.map_seq, Mor.aid_seq, Mor.seq_aid, p.shutter.natural]
  rfl

lemma pair_beam (t : Test p.sys.cone N) :
    Fmt.pair a (t.left.map p.readCut) t.right ≫ₐ r.beam _ _ =
      r.beam _ _ ≫ₐ q.map (p.sys.strike t) := by
  erw [WireSys.strike, Fmt.pair, Fmt.pair, q.map_sum, Mor.sum_seq, Mor.seq_sum]
  exact Finset.sum_congr rfl fun i _ => r.beam_sq (t.left.arr i) (t.right.arr i)

include r

theorem tick (w : p.W = 1) : p.sys.tick = (observeBi a).pull p.readCut := by
  funext t
  change (len D).sb ((q.map _).push (p.cyl _ _)) / p.W =
    (len D).rk (Fmt.pair a (t.left.map p.readCut) t.right)
  erw [w, div_one, ← (len D).rk_seq_monic _ (r.beam_monic _ _), r.pair_beam,
    Length.rk, Mor.range_seq, r.beam_range]
  rfl

variable [Abel N] [Measured N]

theorem audible (w : p.W = 1) (h : Realizable (observeBi a)) : p.sys.Audible := by
  rw [WireSys.Audible, r.tick w]
  exact h.pull _

theorem audible_iff [TensorMeasured N] [RankGenerationAPI] [ModelAPI]
    (w : p.W = 1) (qd : q.SubquotDense) (hs : a.RightScaling) :
    p.sys.Audible ↔ Realizable (observeBi a) := by
  rw [WireSys.Audible, r.tick w]
  exact ((p.generates_readCut qd).rankGenerates.realizable_iff hs).symm

end Display

end OAI.NumberTheory.Langlands.Porthole
