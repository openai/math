module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Mount
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Award
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Payment

/-!
# Receipt transfer across paired periods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Lander
open Pillar (Orchard Annual Cash addC Button)
open scoped Ac

variable {I σ : Type} {M : Machine I} {p p' : Lamps M}
    {s : Station I} {h : Holders p} {h' : Holders p'} {O : Orchard σ}
    {q : Period s h O}
    {k : q.Mount h'}

lemma Paired.inked {A} {P : Piece h A} {a}
    (e : q.Paired k) (u : q.Inked a P) :
    (q.mounted k).Inked (A := A) a (fun i => copyCut (lock h i) (lock h' i) (P i)) := by
  filter_upwards [u, e.full] with t w copy
  obtain ⟨_, cost, sync⟩ := w
  refine ⟨_,copy _ _ _ cost,sync.mono fun i hi => ?_⟩
  exact Sync.map id (fun _ => copyCut (lock h i) (lock h' i)) hi

private lemma buy_copy {B : Bench} {X : B.N} {k l : Locker B}
    (eq : k = l) {p : k.c.Cut X} {u}
    (h : Bought (g := k.gear) k.shelf p u) :
    Bought (g := l.gear) l.shelf (copyCut k l p) u := by
  cases eq; rw [copyCut_self]; exact h

lemma Paired.insured {x a} (e : q.Paired k) (g : q.Good) (g' : (q.mounted k).Good)
    (v : O.Valid a) : (q.mounted k).Insured x a (q.receipt a) := by
  obtain ⟨_, tr⟩ := g'.trusted
  filter_upwards [tr, g.imprint.alignment, g.ae_room v, g'.ae_room v, q.D.epoch.fixed,
    e.full, q.D.epoch.eventually_iff.mp e.locks]
    with t trust imprint room room' f copy locks n pos β ok _ y used
  exact (trust.promising ok).authorized_bought (room_small (room' β ok) pos)
    (copy _ _ _ (Register.Printable.full (imprint β ok).2.1 (room_small (room β ok) pos))) (by
      filter_upwards [used, f, locks] with i used fix eq
      obtain ⟨A, _, pay, z, sz, _, _, buy⟩ := used
      have hh := panel_sync (q := q) (a := (n : ℝ)⁻¹ • a) pay sz.src
      change q.year i = q.year t at fix
      rw [fix] at hh
      apply buy_copy eq
      exact bought_sync sz hh buy)

lemma Paired.finances {D : Type} [AddCommGroup D] [Module ℚ D]
    {fee : D →+ O.Fee} {x a}
    (e : q.Paired k) (g : q.Good) (g' : (q.mounted k).Good)
    (v : O.Valid (fee a)) :
    (q.mounted k).Finances fee (q.reel fee) x a := by
  have u : tickets (q.reel fee) x a = q.receipt (fee a) := by
    funext n
    change q.buy (fee _) = q.buy _
    rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast]
  unfold Finances
  rw [u]
  exact e.insured g g' v

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
