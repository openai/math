module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Deposit
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Booster voucher stocks via unary capital
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.Teller

open Sleeve PIT Supply Filter

variable {I : Type} {M : Machine I} {s : PIT.Station I}


namespace Reel

variable {D ι : Type} {r : Reel M D}

def baton (r : Reel M D) (w : Qty) (a : D) : Baton M := r.leaf w a

variable [AddCommGroup D] [Module ℚ D] {w : Qty} {a : D}

lemma baton_stock (k : r.Knits s w a) :
    (r.baton w a).Stock s w := by
  intro Y hY wid
  have stack : Stack s w Y := ⟨hY, wid.mono fun _ => And.left, wid.mono fun _ => And.right⟩
  have z : ∀ᶠ i in s.U.f, ∃ v, r.leaf w a i (Y i) v := by
    simpa using k 1 zero_lt_one ((one_smul ℚ w).symm ▸ stack)
  filter_upwards [z] with i hi
  obtain ⟨v,vh⟩ := hi
  exact ⟨v,vh.2.2.1,vh⟩

private lemma choose_ev {V : I → Type} {p : ∀ i, V i → Prop} {l : Filter I} (v : ∀ i, V i)
    (h : ∀ᶠ i in l, ∃ x, p i x) :
    ∃ f : ∀ i, V i, ∀ᶠ i in l, p i (f i) := by
  classical
  refine ⟨fun i => if a : ∃ x, p i x then a.choose else v i, ?_⟩
  filter_upwards [h] with i hi using by rw [dite_eq_left hi]; exact hi.choose_spec

lemma Reliable.voucher {c : Award M D} (h : r.Reliable c s w a)
    {L : Ledger s.F D ι} (live : L.live w a)
    {d n : ℕ} (dn : d < n) {Y : Fin n → I → Tokens} {E : Battery M}
    {f : ∀ j, StepOp (Y j) E} (p : (r.baton w a).Paid s w f) :
    Voucher s (c.schedule s L d) w a f := by
  obtain ⟨v,hv⟩ := choose_ev (V := fun i => ∀ j, (M.R i).Mover (Y j i))
    (fun i j => ⟨_,(f j).val i⟩) p.runs
  obtain ⟨nn,ap,disj,pay,rk,u⟩ := p.setup
  have st (j) : Stack s w (Y j) :=
    ⟨u.mono (Eventually.of_forall fun i _ hu =>
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hu⟩), p.steps j, pay j⟩
  refine ⟨⟨nn,ap,disj,pay,rk,u⟩, dn,rfl,live,st,fun j i => v i j,hv.mono (fun _ hi => hi.1),?_⟩
  intro j
  have z := h 1 one_pos (Y := Y j)
  rw [one_smul,one_smul] at z
  refine z (st j) _ ?_
  filter_upwards [hv] with i hi
  exact ⟨1, by constructor; simpa [Baton.allows,baton] using hi.2 j⟩

end Reel

namespace Deposit.Posted

open Wall

variable {R : Roster} {S : Wall.Shape R} {v : Viewer M} {Q : Counter S s.F}
  {D : Deposit s v Q}

theorem breathes (h : D.Posted) {w a} (live : Q.ledger.live w a) :
    Breathes s D.teller.schedule w a D.orchard.dim := by
  obtain ⟨r,hr⟩ := h.capital
  obtain ⟨g,k⟩ := hr w a live
  exact ⟨r.baton w a,Reel.baton_stock k,fun dn _ _ _ => g.voucher live dn⟩
