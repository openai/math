module

public import OAI.NumberTheory.Langlands.GenerationGraph
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.OfCategoryBasic
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
Squares between measured interpretations and the induced maps on cuts.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {A B C D E F : Ac.{0}} [Abel D]

def AI.ppMap {i j : AF A D} (e : AI i j) : i.pp.Hom j.pp where
  app {X} := (e.app X).hom.push
  app_top {X} := (e.app X).sub.map_top
  app_bot {X} := (e.app X).sub.map_bot
  app_sup {X} := (e.app X).sub.map_sup
  app_inf {X} := (e.app X).sub.map_inf
  app_map f p := by
    change (e.app _).hom.push ((i.map f).push _) = (j.map f).push _
    rw [← Mor.seq_push, ← Mor.seq_push, e.natural]
  app_pre f q := by
    change (e.app _).hom.push ((i.map f).pull _) = (j.map f).pull _
    rw [IsoA.push_eq_pull, IsoA.push_eq_pull, ← Mor.seq_pull, ← Mor.seq_pull, e.inv_natural]

variable [Measured D] [Abel E] [Measured E] [Abel F] [Measured F]

structure CutMap (i : AF A D) (j : AF B E) where
  wire : AF A B
  amb : AF D E
  iso : AI (i.seq amb) (wire.seq j)
  scales : ∃ r, amb.Scales r

namespace CutMap

variable {i : AF A D} {j : AF B E} {k : AF C F} (m : CutMap i j) (n : CutMap j k)
  {X Y : A}

theorem exact : m.amb.Exact := m.scales.elim fun _ h => h.exact

@[expose] def cut (p : Sb (i X)) : Sb (j (m.wire X)) :=
  (m.iso.app X).hom.push (m.amb.sub p)

def ppMap : i.pp.Hom (m.wire.seq j).pp :=
  m.iso.ppMap.comp (m.exact.hom.pull i)

theorem ppMap_app (p : Sb (i X)) : m.ppMap (X := X) p = m.cut p := by rfl

theorem continuous (X : A) : Continuous
    (m.cut : Sb (i X) → Sb (j (m.wire X))) := by
  obtain ⟨r,hr⟩ := m.scales
  refine (LipschitzWith.of_dist_le_mul (K := ⟨r, hr.nonneg⟩) fun p q => ?_).continuous
  rw [Sb.dist_eq, Sb.dist_eq]
  exact ((len E).sbDist_push _ _ _).trans_eq (hr.sbDist_mul p q)


def preimage (U : j.pp.Closed) : i.pp.Closed where
  mem {X} p := U.mem (X := m.wire X) (m.ppMap p)
  top {X} := by rw [RawPP.Hom.app_top]; exact U.top
  bot {X} := by rw [RawPP.Hom.app_bot]; exact U.bot
  sup hp hq := by rw [RawPP.Hom.app_sup]; exact U.sup hp hq
  inf hp hq := by rw [RawPP.Hom.app_inf]; exact U.inf hp hq
  map f _ hp := by rw [RawPP.Hom.app_map]; exact U.map (m.wire.map f) hp
  pre f _ hp := by rw [RawPP.Hom.app_pre]; exact U.pre (m.wire.map f) hp

theorem mem_preimage (U : j.pp.Closed) (p : Sb (i X)) :
    (m.preimage U).mem (X := X) p ↔ U.mem (X := m.wire X) (m.cut p) := by rfl

theorem approx {p : Sb (i X)} (hp : i.Approximable p) :
    j.Approximable (m.cut p) := by
  obtain ⟨_,hr⟩ := m.scales
  exact ((hp.sub hr).iso m.iso).of_comp


@[expose] def seq : CutMap i k where
  wire := m.wire.seq n.wire
  amb := m.amb.seq n.amb
  iso := (m.iso.post n.amb).trans (n.iso.pre m.wire)
  scales := by
    obtain ⟨r,hr⟩ := m.scales
    obtain ⟨s,hs⟩ := n.scales
    exact ⟨_,hr.seq hs⟩

theorem seq_cut (p : Sb (i X)) : (m.seq n).cut p = n.cut (m.cut p) := by
  unfold cut
  change (_ ≫ₐ _).push ((m.amb.seq n.amb).sub _) = _
  erw [m.exact.seq_sub, Mor.seq_push, n.exact.sub_push]
  rfl

/-- Changing square by isomorphisms, possibly for just this wire. -/
theorem iso_cut (m' : CutMap i j)
    (a : AI m.amb m'.amb) (e : Mor (m.wire X) (m'.wire X))
    (h : (m.iso.app X).hom ≫ₐ j.map e = (a.app (i X)).hom ≫ₐ (m'.iso.app X).hom)
    (p : Sb (i X)) :
    (j.map e).push (m.cut p) = m'.cut p := by
  rw [cut, cut, ← Mor.seq_push, h, Mor.seq_push, a.push_sub]

theorem graph {f : Mor (i X) (i Y)} {g : Mor (j (m.wire X)) (j (m.wire Y))}
    (h : m.amb.map f ≫ₐ (m.iso.app Y).hom = (m.iso.app X).hom ≫ₐ g) :
    m.cut (i.graphSb f) = (m.wire.seq j).graphSb g :=
  AF.transport_graphSb m.exact m.iso h


end CutMap
end OAI.NumberTheory.Langlands
