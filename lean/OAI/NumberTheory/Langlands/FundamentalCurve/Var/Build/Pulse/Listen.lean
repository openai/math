module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Drift


/-!
# Listening in anchor slats
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}

open Ctx Emb Finset
variable {x y : Ctx R.Bundle} {A B : Shape}

namespace Pulse
variable (p : Pulse T A) (q : Pulse T B)
variable (i : Tick) (s : A.pos → Slat (T.d i) x)

def listen : x.space.Cut :=
  t.tests (univ (α := (j : A.pos) × Fin (s j).count))
    (fun j ↦ ((s j.1).at_ j.2).seat) (fun j ↦ (p.ray j.1).wave i)

lemma insert_listen (e : x.Emb y) :
    cyl[e] (p.listen i s) = p.listen i (fun j ↦ (s j).map e) := by
  rw [listen, insert_tests]
  rfl

lemma listen_join (w : A.pos ⊕ B.pos → Slat (T.d i) x) :
    (p.join q).listen i w = p.listen i (w ∘ Sum.inl) ⊓ q.listen i (w ∘ Sum.inr) := by
  apply eq_of_forall_le_iff
  intro X
  simp [listen, le_tests, Sigma.forall]
  rfl

variable [Ready t]

lemma listen_off (h : p.live = false) : p.listen i s = ⊤ :=
  Ready.valid.tests_top (fun j _ ↦ congrFun (p.off h j.1).1 i)

lemma core_listen (hx : x.Neutral) : t.s.Core x.space (p.listen i s) :=
  Ready.valid.core_tests hx

lemma act_listen (hx : x.Neutral) {z : Tick → TimeGroup G} {w}
    (h : Tendsto z later (𝓝 w)) :
    t.s.act x.space (z i) (p.listen i s) = (p.move h).listen i s :=
  Ready.valid.act_tests hx _

lemma screen_listen (hx : x.Neutral) {w} (hw : 0 < w)
    (X : (x.pair ((T.d i).cell w)).space.Cut) :
    X ≤ (T.d i).screen w x (p.listen i s) ↔
      ∀ j, ∀ k < (s j).count,
        X ≤ t.edge ((Tile.root (T.d i) hw).seat.map (inr ..))
          (((s j).at_ k).seat.map (inl ..)) ((p.ray j).wave i) := by
  rw [Deck.screen, listen, tests, Ready.valid.sections_finset_inf hx.space
    (fun _ _ ↦ Ready.valid.core_test _ _ hx) hw.le, insertA_finset_inf]
  simp [Ready.valid.sections_test _ _ hx hw.le, insert_edge, Finset.le_inf_iff,
    Sigma.forall, Fin.forall_iff]
  rfl

end Pulse
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
