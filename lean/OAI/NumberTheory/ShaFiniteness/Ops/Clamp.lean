module

public import OAI.NumberTheory.ShaFiniteness.Ops.Gains

/-!
# Clamping the move cuts to a bin

A bin is an interval of cuts. When we charge *within* the interval we
must use the associated graded move cuts. We give a criterion that
this clamping can only improve relative charged degrees. Namely, we
ask for equality in the gain lower bound at the upper endpoint cut.
This says the charge already does as much damage there as the relative
position of the flag would allow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS
open OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : FS D)
    {p : Nat.Primes} {g : Levels} {Q R : VPlace D.K p → S.State}

def pay (Q : VPlace D.K p → S.State) (x : S.State) : ℝ :=
  ∑ v, v.weight * pair (Q v) x

lemma continuous_pay :
    Continuous (fun x : (VPlace D.K p → S.State) × S.State => S.pay x.1 x.2) := by
  unfold pay
  fun_prop

lemma rel_charge_le (h : ∀ v, g.Supports (Q v)) (k : ∀ v, g.Supports (R v))
    (le : Q ≤ R) (H) {A B : S.states} (hAB : A ≤ B) :
    S.tape.deg (S.charges g Q ++ H) B - S.tape.deg (S.charges g Q ++ H) A ≤
      S.tape.deg (S.charges g R ++ H) B - S.tape.deg (S.charges g R ++ H) A := by
  have hi := S.rel_gain_le (fun v => (h v).simple) (fun v => (k v).simple)
    le H (S.adm A) (S.adm B) hAB
  linarith [S.gain_eq h H (S.adm A), S.gain_eq h H (S.adm B),
    S.gain_eq k H (S.adm A), S.gain_eq k H (S.adm B)]

lemma rel_clamp (h : ∀ v, g.Supports (Q v)) {H} {A B X : S.states}
    (sat : S.gain Q H B ≤ S.pay Q (indic B))
    (ha : A ≤ X) (hb : X ≤ B) :
    let H' := (g.moves Q).instCut (fun W : S.states => ((W ⊓ B) ⊔ A).val) ++ H
    S.tape.deg (S.charges g Q ++ H) X - S.tape.deg (S.charges g Q ++ H) A ≤
      S.tape.deg H' X - S.tape.deg H' A := by
  let l v (i : Fin g.n) : S.states := cut (Q v) (g i.succ)
  have anti v : Antitone (l v) := fun _ _ le =>
    antitone_cut _ (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr le))
  let q v : S.State := g.flag (fun i => l v i ⊓ B)
  let r v : S.State := g.flag (fun i => (l v i ⊓ B) ⊔ A)
  have cq v (i : Fin g.n) : cut (q v) (g i.succ) = l v i ⊓ B :=
    g.cut_flag (fun _ _ e => inf_le_inf (anti v e) le_rfl) _
  have cr v (i : Fin g.n) : cut (r v) (g i.succ) = (l v i ⊓ B) ⊔ A :=
    g.cut_flag (fun _ _ e => sup_le_sup (inf_le_inf (anti v e) le_rfl) le_rfl) _
  have sq v : g.Supports (q v) := g.supports_flag _
  have sr v : g.Supports (r v) := g.supports_flag _
  have qQ : q ≤ Q := fun v => (sq v).le (h v) (fun i => by rw [cq]; exact inf_le_left)
  have qr : q ≤ r := fun v => (sq v).le (sr v) (fun i => by rw [cq, cr]; exact le_sup_left)
  have e : S.pay Q (indic B) = S.pay q (indic B) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold indic
    rw [(h v).pair_ind_eq, (sq v).pair_ind_eq]
    simp only [cq, l, inf_assoc, inf_idem]
  have b : S.gain Q H B ≤ S.gain q H B :=
    sat.trans (e.trans_le (S.le_gain (fun v => (sq v).simple) _ _))
  intro H'
  have he : H' = S.charges g r ++ H := by
    unfold H'
    rw [g.instCut_moves Q (fun W : S.states => ((W ⊓ B) ⊔ A).val)]
    simp only [charges_eq, cr, l]
  rw [he]
  refine le_trans ?_ (S.rel_charge_le sq sr qr H ha)
  have k := S.rel_charge_le sq h qQ H (bot_le (a := A))
  simp only [CompleteSublattice.coe_bot, Tape.deg_bot] at k
  linarith [S.gain_eq h H (S.adm B), S.gain_eq sq H (S.adm B),
    S.rel_charge_le sq h qQ H hb]

end OAI.NumberTheory.ShaFiniteness.FS
