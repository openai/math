module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Bank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Seal.SealGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-! # Sealing a whole scene -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

variable {f : Filter ℕ}

lemma Emb.seal {P Q : Plate} {i : P.obj → Q.obj} (g : Emb P Q i)
    {c : Chart Q.obj (Fin 2)} (h : Seal f Q.c c)
    (eq : Q.c.deg (i ⊤) = c.deg (i ⊤)) :
    Seal f P.c (g.withChart c (h.reg g.reg_top)).c where
  reg hp := h.reg ((g.reg _).mpr hp)
  total := g.deg_top.symm.trans eq
  upper X hx x hg a ha t b hb := by
    have v := h.upper X hx (i x) hg _ (fun n => (g.reg _).mpr (ha n))
      (by simpa [g.foot.dist] using t) b hb
    simpa only [fun n => g.d X (ha n)] using v
  get x hx := by
    obtain ⟨v,hv,t,r⟩ := h.get_between bot_le Q.c.reg_bot g.reg_top
      (by rw [Q.c.deg_bot,c.deg_bot]) eq ⟨i x, bot_le,g.mono le_top⟩ hx
    choose y ey using fun n => g.onto _ (v n).upper
    have hy n : P.c.reg (y n) := (g.reg _).mp (by rw [ey]; exact hv _)
    simp only [← ey,g.foot.dist] at t
    simp only [← ey, fun X n => g.d X (hy n)] at r
    exact ⟨y,hy,t,r⟩

structure Patch (f : Filter ℕ) (S : Scene) where
  good : S.Valid
  c : Chart S.L.obj (Fin 2)
  «seal» : Seal f S.L.c c
  closed : c.Closed

namespace Patch

variable {S : Scene} (p : Patch f S)

def stage : Scene where
  L := S.L.withChart p.c
  X := p.good.embX.withChart p.c (p.seal.reg p.good.embX.reg_top)
  Z := p.good.embZ.withChart p.c (p.seal.reg p.good.embZ.reg_top)
  iX := S.iX
  iZ := S.iZ
  n := S.n
  F := S.F
  regular k := p.seal.reg ((p.good.embZ.reg _).mpr (S.regular k))

lemma closed_X : p.stage.X.c.Closed :=
  p.good.embX.foot.closed p.c _ p.closed

variable [f.NeBot]

private lemma strict :
    S.L.c.deg S.x = p.c.deg S.x ∧ S.L.c.deg S.z = p.c.deg S.z := by
  have hx : S.L.c.reg S.x := p.good.embX.reg_top
  have hz : S.L.c.reg S.z := p.good.embZ.reg_top
  have e : S.L.c.deg ⊤ = S.L.c.deg S.x + S.L.c.deg S.z := by
    rw [p.good.strict,p.good.embX.deg_top,p.good.embZ.deg_top]
  have o := one_interior (ι := Fin 2)
  have i := interior_subset o
  have a := p.c.supermod 1 i (p.seal.reg hx) (p.seal.reg hz)
  rw [p.good.sup,p.good.inf,p.c.deg_bot,← p.seal.total,e,
    LinearMap.add_apply, LinearMap.zero_apply] at a
  have b := p.seal.le i hx
  have c := p.seal.le i hz
  unfold Chart.d at b c
  refine ⟨Seal.touch_eq o (fun _ h => p.seal.le h hx) ?_,
    Seal.touch_eq o (fun _ h => p.seal.le h hz) ?_⟩ <;> linarith

lemma sealX : Seal f S.X.c p.stage.X.c := p.good.embX.seal p.seal p.strict.1
lemma sealZ : Seal f S.Z.c p.stage.Z.c := p.good.embZ.seal p.seal p.strict.2

lemma valid : p.stage.Valid where
  embX := p.good.embX.with_emb ..
  embZ := p.good.embZ.with_emb ..
  inf := p.good.inf
  sup := p.good.sup
  grade_size := p.good.grade_size
  strict := p.seal.total.symm.trans (p.good.strict.trans
    (congrArg₂ (· + ·) p.sealX.total p.sealZ.total))

end Patch
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
