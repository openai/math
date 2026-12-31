module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost.Meter
public import OAI.NumberTheory.Langlands.BenchLiberate
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Image cost and pullback on passive wires. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye

open scoped Ac

variable {B : Bench} {H : Heart} (e : B.Eye H) {X Y : B.N}

/-- The cost on the passive category from this viewpoint. -/
def toll : Supply.Cost B.N where
  rank := B.rank
  cost f := e.cost (B.F.map f)

/-- Length in rank units. -/
def tariff : Length H.C ℝ where
  toFun X := len H.C X / e.scale
  zero := by rw [Length.zero, zero_div]
  add h := by rw [(len H.C).add h, add_div]
  nonneg X := div_nonneg ((len H.C).nonneg X) e.scale_pos.le

@[simp] theorem toll_rank (X : B.N) : e.toll.rank X = B.rank X := rfl

theorem toll_cost (f : Mor X Y) :
    e.toll.cost f = (len H.C).rk (e.eval.map f) / e.scale := rfl

theorem tariff_eval (X : B.N) : e.tariff (e.eval X) = B.rank X := by
  change len _ _ / _ = _
  rw [e.len_eval, mul_div_cancel_left₀ _ e.scale_pos.ne']

variable {e}

theorem Power.meter (w : e.Power) (h : w.T.Coherent) : e.toll.Meter where
  rank_unit := B.rank_unit
  reads := ⟨{
    C := H.C
    ℓ := e.tariff
    eval := e.eval
    rank X := (e.tariff_eval X).symm
    cost _ := rfl
    S := w.T
    moduleData := w.m
    spec := {
      rank := {
        nonneg := B.rank_nonneg
        iso i := B.rank_eq (B.F.iso i)
        bip := B.rank_bip
        tensor := B.rank_tensor
      }
      coherent := h
      right_exact Y := (w.scales Y).exact
      len A Y := by
        change len _ ((w.T.right Y) A) / e.scale = len _ A / e.scale * B.rank Y
        rw [(w.scales Y).len_mul, mul_comm, mul_div_right_comm]
    }
  }⟩

theorem agree_of_eq {f g : Mor X Y} (h : e.eval.map f = e.eval.map g) :
    e.toll.Agree f g := by
  unfold Supply.Cost.Agree
  rw [toll_cost, AF.map_sub, h, sub_self, Length.rk_zero, zero_div]

theorem toll_pullback (he : e.Rich) (h : B.HasSpread) : e.toll.Pullback := by
  intro X Y Z f p
  obtain ⟨E, q, t, hr, hd, ha⟩ := pullback he h f p
  refine ⟨E, _, q, t, hr, agree_of_eq ha, ?_⟩
  unfold Supply.Cost.deficit
  rw [toll_rank, toll_rank, B.rank_tensor, hr, mul_one]
  exact hd

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye
