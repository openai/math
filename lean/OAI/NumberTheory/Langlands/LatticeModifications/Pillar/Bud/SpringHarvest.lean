module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bud.SpringCrest
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.LedgerCubic
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Twins
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.SalaryKit

/-!
# Peeling assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Filter Supply
open scoped Ac

namespace Bud
open Holders
open scoped Topology

variable {I σ H : Type} [AddCommGroup H] {M : Machine I}
variable {s : Station I} {p : Lamps M} {O : Orchard σ} {q : Annual s p O H}
variable {h : Holders p} {F : O.Fee → h.Panel}
variable {w x y : Qty} {a b c : O.Fee} {t : ℝ}

open Annual Cube
variable {n : ℕ}

open Mirror

section
variable {Y : Fin n → I → Tokens} {E : Battery M}
variable {g : ∀ j, Button M (Y j)} {f : ∀ j, StepOp (Y j) E}

theorem play (s : Station I) (g : ∀ j, Button M (Y j))
    (r : ∀ j, ∀ᶠ i in s.U.f, (M.bench i).rank (g j i).carrier = 1) :
    ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), Plays s f g := by
  let z := fun i => Mixer.make fun j => g j i
  refine ⟨fun i => (z i).C, fun j i => (z i).send j, ?_⟩
  exact (eventually_all.mpr r).mono fun i h =>
    Mixer.make_runs (M.bench i).sizeRank (M.bench i).rank_unit h

theorem Sun.pay (u : Sun q h F) (plays : Plays s f g) {j}
    (hw : s.F.White w) (k : Steps s w (Y j)) (d : q.Earns (g j) 0 a)
    (hb : O.Valid b) (hb' : O.Valid (b+a)) :
    h.Pay s x (F b) (F (b+a)) (f j) := by
  intro A m z fit
  let B i := A i ∪ Y j i
  have za := u.warm.post z
  have zb : q.Post 0 B m := u.step hw k A m za fit
  apply ((((u.warm.frame _ hb).wr A E).map (payment (f j) A B)).incl
    ((u.warm.frame _ hb').wr B E) u.ready.rate).mp
  have r := (d.clears 0 A B m za (by rwa [add_zero])
    ⟨fit,.of_forall fun _ => rfl⟩).carry b hb hb'
  apply r.congr'
  filter_upwards [plays] with i hi
  unfold Annual.cost
  rw [add_zero]
  refine congrArg (· / _) ?_
  exact (hi.cost (G := q.G i) j (q.shelf 0 A b i)
    ((M.book i).mul (A i) _ (B i)) (q.shelf 0 B (b+a) i)).symm

end

theorem n_valid (ha : O.Valid a) (n : ℕ) : O.Valid (n • a) := by
  induction n with
  | zero => rw [zero_smul]; exact .zero
  | succ n ih => rw [succ_nsmul]; exact ih.add ha

theorem licensed {x' : σ → ℝ} {Y} {g : Button M Y} (d : q.License g O.native 0 x' a) :
    q.Voucher g O.native 0 x' a := by
  refine ⟨d.earns,fun c hc l => ?_⟩
  obtain ⟨y,r,e,_⟩ := d.raises c hc l
  exact ⟨y,r,e⟩

private theorem stack_impl {Y : Fin (n+1) → I → Tokens} {E : Battery M}
    {P Q : h.Panel} {f : ∀ j, StepOp (Y j) E}
    (t : ∀ᶠ i in s.U.f, h.translate 1 i = p.τ i)
    (k : ∀ A m, OrdMark s x A m → Fits s A m (full Y) → stacked s P Q A m f) :
    h.Generates s x P Q f := by
  exact ⟨t,k⟩

theorem Sun.cusp (u : Sun q h F) (dim : O.dim < n+1) : Cusp q h F n := by
  let := boardKit
  let := kit.{1}
  intro w x y a b hw ha hb
  let l := (n+1) • a
  have vl : O.Valid l := n_valid ha.valid _
  have vc := hb.add ha.valid
  apply peeling_one
  intro Y hY
  choose g d using fun j => u.promotes _ hw _ (hY.steps j) _ ha
  obtain ⟨E,f,plays⟩ := play s g fun j => (d j).earns.rank
  have r : RankOne M s.U E := plays.mono fun _ p => p.one
  refine ⟨u.full_raise hw hY (Nat.succ_pos _) vl vc,E,f,r,
    stack_impl u.warm.tau ?_,
    fun j => u.pay plays hw (hY.steps j) (d j).earns hb vc⟩
  intro A m z fit
  exact u.stacks (n_valid ha.valid _) vl r (finish_post u fit hY hw (u.warm.post z))
    (u.recovers_block u.ready.cubic dim hw a ha hY (fun j => licensed (d j))
      plays (u.warm.post z) fit)

theorem Sun.summer (u : Sun q h F) (ha : O.Valid a) : h.Green s (F a) :=
  u.green (u.cusp (Nat.lt_succ_self O.dim)) _ ha

end Bud

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
