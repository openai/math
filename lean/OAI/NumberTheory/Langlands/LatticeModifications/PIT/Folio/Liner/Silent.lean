module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-! # Two trivial ambient actions -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner

open Filter

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
variable [Serre.Available.{0}] {s : F.Setting} (L : F.Liner s)

private lemma read_silent {x y p q} (u : F.roll.live x p) (v : F.roll.live y q)
    {a : MX M (F.box x p) (F.box y q)} (h : a.Same F.U 0) :
    L.read u v a = 0 := by
  unfold read Bench.Setting.arr
  rw [← s.plan.map_zero]
  apply s.plan.map_congr_ae
  apply h.mono
  intro i e
  beta_reduce
  unfold MX.fire
  rw [e]
  simp

lemma hush {x} {p q : F.Token} (a : MX M p.val.box q.val.box) (h : a.Same F.U 0)
    (u : F.roll.live x p) (v : F.roll.live x q) :
    L.read u v (a.wl (F.bill.context x).sheet.box) = 0 := by
  have hh := h.wl (F.bill.context x).sheet.box
  rw [MX.wl_zero] at hh
  exact L.read_silent u v hh

private lemma read_identity {x p} (u : F.roll.live x p) :
    L.read u u (.id _ _) = aid _ := by
  unfold read Bench.Setting.arr
  rw [← s.plan.map_aid]
  apply s.plan.map_congr
  intro i
  beta_reduce
  rw [MX.fire_id]
  exact Bench.Eye.map_aid ..

lemma still {x a b p} (e : (relief F.eff).edge a b)
    (u : F.roll.live (x,a) p) (v : F.roll.live (x,b) p) :
    L.read u v (F.stroke (x := (x,a)) (y := (x,b)) (.vertical x e) p) = aid _ := by
  change L.read u u (F.bill.carry (x := (x,a)) (y := (x,a)) p (.id M _)) = _
  rw [F.bill.carry_id]
  exact L.read_identity _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner
