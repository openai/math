module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Action
public import OAI.Combinatorics.Langlands.GradeLimit

/-!
# Laying the graded readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open Combinatorics.Langlands

open scoped Ac

open ArithmeticIntersections Arith
open Filter hiding map_sup map_inf
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

variable {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  (c : ∀ i, RankStair (n i) (L i)) (k : I → ℝ)

private theorem lay {N : Type*} [CompleteLattice N] [Ranked N]
    {M : I → Type*} [∀ i, CompleteLattice (M i)] [∀ i, Ranked (M i)] [∀ i, CutOK (M i)]
    (F : RankLimit U M 1 N) (hk : ∀ i, 0 ≤ k i)
    (φ : ∀ i, L i → M i) (h : ∀ᶠ i in U.f, Stages (c i) (k i) (φ i))
    (z : (∀ i, L i) → N) (e : ∀ x, F (fun i => φ i (x i)) = z x) :
    ∃ G : GradeLimit U n L k N, G.cut = z ∧ G.stair = c := by
  classical
  let g i : (c i).Gr → M i :=
    if h : Stages (c i) (k i) (φ i) then h.choose else fun _ => ⊥
  have hg : ∀ᶠ i in U.f, Fit (k i) (g i) ∧ ∀ x, g i ((c i).grade x) = φ i x := by
    filter_upwards [h] with i hi
    unfold g; rw [dite_eq_left hi]; exact hi.choose_spec
  let G : GradeLimit U n L k N := {
    stair := c
    lim := {
      toFun x := F (fun i => g i (x i))
      nonneg := .of_forall hk

      tendsto_rk' x := (F.tendsto_rk (fun i => g i (x i))).congr' (by
        filter_upwards [hg] with i hi
        rw [hi.1.rank, Pi.one_apply, one_mul])
      map_top' := (F.congr (y := ⊤) (hg.mono fun _ hi => hi.1.top)).trans F.map_top'
      map_bot' := (F.congr (y := ⊥) (hg.mono fun _ hi => hi.1.bot)).trans F.map_bot'
      map_sup' x y := by rw [← map_sup]; exact F.congr (hg.mono fun _ hi => hi.1.sup _ _)
      map_inf' x y := by rw [← map_inf]; exact F.congr (hg.mono fun _ hi => hi.1.inf _ _)
    }
  }
  refine ⟨G, funext fun x => ?_, rfl⟩
  change F (fun i => g i _) = _
  rw [← e]
  exact F.congr (hg.mono fun i hi => hi.2 (x i))

namespace Rack

variable {R : Rail A n} {w : ℝ} (m : Rack r R)

theorem dry_grade [∀ i, (A i).R.Coherent] (h : R.Ready U w)
    (hk : ∀ i, 0 ≤ k i) (f : ∀ i, L i → (R.X i).Cut)
    (hf : ∀ᶠ i in U.f, Fit (k i) (f i) ∧ ∀ j, f i (c i j) = (R.s i).c j) :
    ∃ G : GradeLimit U n L k m.Raw,
      G.cut = (fun x => m.dry (fun i => f i (x i))) ∧ G.stair = c :=
  lay c k (m.lim h.active) hk (fun i => (R.s i).dry ∘ f i)
    ((h.stack.and hf).mono fun _ hi => hi.1.stages_dry.pre hi.2.1 hi.2.2)
    _ (fun _ => (m.dry_eq h.active _).symm)

variable [GoodModelAPI]

@[instance_reducible]
def rain (h : R.Active U) (p a b) :
    RankLimit U (fun i => Win (R.Y i) p a b) 1 (Win m.Z p a b) where
  toFun := (r.prime p).win (m.q h) a b
  nonneg := .of_forall fun _ => zero_le_one
  tendsto_rk' x := by
    simp only [Pi.one_apply, one_mul]
    exact (r.prime p).tendsto_deg_win _ _
  map_top' := (r.prime p).win_top _
  map_bot' := (r.prime p).win_bot _
  map_sup' := (r.prime p).win_sup _
  map_inf' := (r.prime p).win_inf _

variable [∀ i, (A i).R.Coherent] [∀ i, (A i).R.Complete]
  [∀ i p, ((A i).prime p).canSpec.Good]

theorem wet_grade [B.R.Complete] (h : R.Ready U w)
    (hk : ∀ i, 0 ≤ k i) (p a b) (f : ∀ i, L i → Win (R.X i) p a b)
    (hf : ∀ᶠ i in U.f, Fit (k i) (f i) ∧ ∀ j, f i (c i j) = sp _ p a b ((R.s i).c j)) :
    ∃ G : GradeLimit U n L k (Win m.Z p a b),
      G.cut = (fun x => m.wet p a b (fun i => f i (x i))) ∧ G.stair = c :=
  lay c k (m.rain h.active p a b) hk (fun i => (R.s i).wet _ a b ∘ f i)
    ((h.stack.and hf).mono fun i hi =>
      (hi.1.stages_wet ((A i).prime p).canSpec a b).pre hi.2.1 hi.2.2)
    _ (fun _ => (m.wet_eq h.active ..).symm)

end Rack

namespace Rack

variable [∀ i, (A i).R.Coherent]
  {R : Rail A n} {w : ℝ} (m : Rack r R) (h : R.Ready U w)

include h

theorem dry_rank (x) :
    Tendsto (fun i => rk (x i)) U.f (𝓝 (rk (m.dry x))) := by
  rw [m.dry_eq h.active]
  refine ((m.lim h.active).tendsto_rk (R.dry x)).congr' ?_
  filter_upwards [h.stack] with i hi
  rw [Pi.one_apply, one_mul]
  exact (hi.stages_dry.rank (x i)).trans (one_mul _)

theorem dry_top : m.dry (fun _ => ⊤) = ⊤ := by
  rw [m.dry_eq h.active]
  exact ((m.lim h.active).congr (y := ⊤) (h.stack.mono fun _ hi => hi.stages_dry.top)).trans
    (m.lim h.active).map_top'

theorem read_top : m.Read (fun _ => ⊤) ⊤ := by
  rw [Read, m.dry_top h]
  exact ⟨m.span.visible_top, m.span.send_top⟩

theorem dry_congr {x y} (e : ∀ᶠ i in U.f, x i = y i) : m.dry x = m.dry y := by
  rw [m.dry_eq h.active, m.dry_eq h.active]
  exact (m.lim h.active).congr (e.mono fun i => congrArg (R.s i).dry)

variable {m}

theorem Read.rank {x z} (hx : m.Read x z) :
    Tendsto (fun i => rk (x i)) U.f (𝓝 (rk z)) :=
  (by rw [← hx.2, hx.1.rk]; exact m.dry_rank h _)

end Rack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
