module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MonoView
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkedValue

/-! # Monochromatic liner -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

open Filter
open scoped Ac Topology

variable [Serre.Available.{0}]
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

structure Monocle (F : Folio M D ι) (o : Office M D) where
  v : MonoView F.hedge.st F.edict.head o F.reader
  one : Tendsto (fun i => (o.lamp i).eye.scale) F.U.f (𝓝 1)
  valuable (x) (p : F.Token) :
    F.roll.live x p → Valuable F.hedge.st F.edict.head (F.bill.plate x p.val)

variable {F : Folio M D ι} {o : Office M D}
namespace Monocle

omit [Serre.Available] in
lemma valuable_stocked [CastLaw] {b} (s : F.bill.Stocked b) (pad : 0 ≤ F.edict.st.pad)
    (x) (p : F.Token) (h : F.roll.live x p) :
    Valuable F.hedge.st F.edict.head (F.bill.plate x p.val) := by
  rw [show F.hedge.st = F.edict.st from s.station]
  exact (s.lit h).toValue pad s.basic.heading

variable (m : F.Monocle o)

abbrev setting : F.Setting where
  H i := (o.lamp i).H
  eye i := (o.lamp i).eye
  one := m.one


include m in
lemma bound : F.Bound := by
  intro x p h
  obtain ⟨c,k⟩ := m.v.ok (m.valuable _ _ h)
  use 2*c
  filter_upwards [k,m.one.eventually_const_le (show 1/2 < (1:ℝ) by norm_num)] with i hi he
  change len _ ((o.lamp i).eye.eval (M.value (F.box x p) i)) ≤ c at hi
  rw [Bench.Eye.len_eval] at hi
  have t := (mul_le_mul_of_nonneg_right he ((M.bench i).rank_nonneg _)).trans hi
  linarith only [t]

@[instance_reducible]
def liner : F.Liner m.setting where
  bound := m.bound
  view := m.v.see
  mask := o.mask
  row _ _ h := m.v.ι (m.valuable _ _ h)

variable {m}

lemma bare (w : m.v.Whole) : m.liner.Bare := by
  have e (x p h) : (m.liner.row x p h).IsIso := w _
  refine ⟨⟨m.v.scales, ?_, ?_, ?_⟩, e⟩
  · intro x p h
    exact (e x p h).imp fun _ k => k.1
  · intro x p q u hp hq
    exact w.natural (m.valuable _ _ hp) (m.valuable _ _ hq) (F.ray x u)
  · intro x y e p hx hy
    exact w.natural (m.valuable _ _ hx) (m.valuable _ _ hy) (F.stroke e p)


lemma tracks [CastLaw] (m : F.Monocle o) {b}
    (s : F.bill.Stocked b) (v : (o.lease F.edict.st).Admits F.edict)
    (split : ∀ {x y : m.setting.E} (i : Mor x y), i.Monic → i.SplitMono) :
    m.liner.Tracks := by
  refine ⟨m.v.scales, fun _ _ h => split _ (m.v.monic (m.valuable _ _ h)), ?_, ?_⟩
  · intro x p q u hp hq
    refine m.v.lease_natural (m.valuable _ _ hp) (m.valuable _ _ hq) (F.ray x u) ?_
    rw [show F.hedge.st = F.edict.st from s.station]
    exact s.toSetup.pass_packet v hp hq (F.edict.program.go_rep u)
  · intro x y e p hx hy
    refine m.v.lease_natural (m.valuable _ _ hx) (m.valuable _ _ hy) (F.stroke e p) ?_
    rw [show F.hedge.st = F.edict.st from s.station]
    exact s.cast.pass v e p hx hy

end Monocle
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
