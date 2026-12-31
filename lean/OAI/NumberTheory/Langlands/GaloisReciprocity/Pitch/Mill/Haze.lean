module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Vanishing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Act
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
Single-scale envelope, still on the dual seat.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

namespace Mill
variable [R.Coherent] {C : ℝ} {o : Mill R E g κ j}
variable {B : Alphabet}

abbrev tw (A) (f : B.Gate B) := (Lab.Gate.refl A).prod f

structure Haze (o : Mill R E g κ j) (σ : Scale) (M : ℝ)
    (y : g.F.board.Flag A) (D : g.S.Flag B) where
  bounded : (g.F.board.adjoin y D).Bounded
  pos : 0 < M
  large : σ.Large
  L : Shape g.K
  adm : σ.Admissible L
  x : (g.F.slot L).Cut A
  N : ℝ
  cloud : o.D.Cloud
    ((g.F.slot L).push (.left A B) x) (g.S.run (.right A B) D)
    (g.F.board.adjoin y D) M N (M * L.mass)

variable {σ : Scale} {M N : ℝ} {y : g.F.board.Flag A} {D : g.S.Flag B}

lemma Valid.haze (s : o.Valid C) (hy : σ.Activated g M y)
    (hN : 0 < N) (hD : D.InRange (-N) N) (hl : σ.Large) :
    Nonempty (o.Haze σ M y D) := by
  have hb := g.F.board.adjoin_bounded (F := y) (D := D)
    ⟨_,_,hy.range s.sound⟩ ⟨_,_,hD⟩
  obtain ⟨hp,L,x,ha,rfl,hf⟩ := hy
  have hc := s.mantle.cloud ha.active ha.1 (Port.apart A B)
    hp.le hN.le x hf D hD
  rw [Screen.play_run] at hc
  exact ⟨⟨hb,hp,hl,L,ha,x,N,hc.some⟩⟩

lemma Haze.invariant (h : o.Haze σ M y D) {f : B.Gate B}
    (hf : g.S.run f.port D = D) (w t) :
    OrderDual.toDual (o.M.r.weave (o.k.t.T w) (tw A f).port ((h.cloud.v w).ge t).ofDual) =
      (h.cloud.v w).ge t := by
  have e : (tw A f).port = (Port.refl A).prod f.port := rfl
  apply h.cloud.invariant
  · rw [e, ← Rack.push_trans, Port.left_prod, Rack.push_trans, Rack.push_refl]
  · rw [e, ← Rack.run_trans, Port.right_prod, Rack.run_trans, hf]

end Mill
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
