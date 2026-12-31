module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Insert
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Tactic.Linarith

/-!
# Clearing or finding a blocking transformation

Dichotomy over a single year. If the cell maps cannot make a
large enough image at the given object, we get a trial row
(with any prescribed copy counts) failing there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}
open Shuttle.Inversion Supply

variable {ι : Type} [Fintype ι]

abbrev Copies (k : ι → ℕ) := (i : ι) × Fin (k i)

/-- Inputs to `Insert.Row`. -/
structure Faucet (e : B.Eye W) (Y : ι → B.N) (k : ι → ℕ) (η : ℝ) where
  L : B.N
  rank : B.rank L = 1
  P : ι → B.N
  trim : ∀ i, Mor (P i) (Y i ⊗ₒ L)
  fee (i) : shortfall (e.eval.map (trim i)) ≤ η
  rotor : Spigot (bipro fun j : Copies k => P j.1)
  hot : rotor.Rotor B.rank

variable {k : ι → ℕ} {η : ℝ}

namespace Faucet
variable {Y : ι → B.N} (p : Faucet e Y k η)

abbrev src := p.rotor.carrier
abbrev dst := p.L ⊗ₒ p.src

theorem rank_src : B.rank p.src = 1 := p.hot.rank
theorem rank_dst : B.rank p.dst = 1 := by rw [dst, B.rank_tensor, p.rank, p.rank_src, one_mul]

def leg (j : Copies k) : Mor p.src (Y j.1 ⊗ₒ p.dst) :=
  Insert.through (p.trim j.1) (Insert.leg p.rotor j)

end Faucet

variable {S : Screen R e} {w : e.Power} {v d : ι → G} {z : G}
variable (t : ∀ i, S.toDisplay.Step w (v i) (d i) z)

abbrev row (p : Faucet e (R.v ∘ d) k η) :=
  delta (fun j : Copies k => t j.1) p.leg

/-- Any column in a step plan becomes a cell map realizing the column. -/
private theorem column {v d} (t : S.toDisplay.Step w v d z) (X : S.H.C)
    (a : Mor (e.eval (tUnit B.N)) (S.slot v X)) :
    ∃ (f : Mor (S.jack v) X)
      (u : IsoA (w.T (e.eval (tUnit B.N)) (R.v d)) (S.slot z (S.jack v))),
      w.T.map a (aid (R.v d)) ≫ₐ t.act.app X = u.hom ≫ₐ (S.slot z).map f := by
  let g := S.socket v t.start
  obtain ⟨f,hf⟩ := (g.reads X).2 a
  refine ⟨f, ((w.T.right _).iso g.pin).trans t.unit.iso, ?_⟩
  change ((w.T.right (R.v d)).map a) ≫ₐ _ =
    ((w.T.right _).map _ ≫ₐ t.act.app _) ≫ₐ _
  change _ ≫ₐ _ = a at hf
  erw [← hf, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, ← t.act.natural]

  rfl

theorem clear_or_block (ready : Ready w) (k : ι → ℕ) (X : S.H.C)
    {δ ε : ℝ} (hd : 0 < δ) (hdη : 2*δ ≤ η)
    (he : Fintype.card ι * (2*δ) ≤ ε/2)
    {n : ℕ} (hn : len W.C (S.slot z X) - ε ≤ n * δ) :
    (∃ f : Mor (bipro fun j : ι × Fin n => S.jack (v j.1)) X,
      shortfall ((S.slot z).map f) ≤ ε) ∨
    ∃ p : Faucet e (R.v ∘ d) k η, ε/2 ≤ shortfall ((row t p).app X) := by
  let F : ∀ i, Mor (w.T (S.slot (v i) X) ((R.v ∘ d) i)) (S.slot z X) :=
    fun i => (t i).act.app X
  let b := len W.C (S.slot z X) - ε/2
  by_cases h : Robust w F η b
  · left
    have nn : b - ε/2 ≤ n * δ := by unfold b; linarith only [hn]
    obtain ⟨a,ha⟩ := invert w F ready h hd hdη he nn
    choose f u eq using fun j => column (t j.1) X (a j)
    refine ⟨bipro.desc f, ?_⟩
    have rwk := rk_row_bridge _ _ _ u eq
    have low := ha.trans rwk.le
    unfold shortfall
    unfold b at low
    linarith only [low]

  · right
    unfold Robust at h
    push Not at h
    obtain ⟨L,hL,P,g,fee,low⟩ := h
    obtain ⟨a,ha⟩ := ready.supply (bipro fun j : Copies k => P j.1)
    let p : Faucet e (R.v ∘ d) k η := ⟨L,hL,P,g,fee,a,ha⟩
    have bad : (len W.C).rk ((row t p).app X) ≤ b :=
      (through_le w F ready.coherent g Sigma.fst (Insert.leg a) ha.rank).trans low.le
    refine ⟨p, ?_⟩
    change _ ≤ len W.C ((w.T.right p.dst) (S.slot z X)) - _
    rw [(w.scales _).len_mul, p.rank_dst, one_mul]
    exact le_sub_comm.mp bad

end OAI.NumberTheory.Langlands.LatticeModifications.Console
