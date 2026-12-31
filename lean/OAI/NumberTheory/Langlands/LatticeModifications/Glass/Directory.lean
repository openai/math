module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall.Returns
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Roster

/-!
# Theater directory and grain count
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open scoped Classical
open Chorale Role Crystal
variable {v : Viewport U} {d : Day Z (Ax S)} {N : Stand r.v Z}
  {h : Theater N v} {c : Cast Z}

def Day.grain (d : Day Z (Ax S)) (r : Station I l y) (c : Cast Z) (i) :=
  c.purse r i / d.interest

namespace Theater

abbrev grain (h : Theater N v) (d : Day Z (Ax S)) := d.grain r h.leads

lemma purse_pos (ad : h.Admits c) (i) : 0 < c.purse r i :=
  Finset.prod_pos fun k _ => (ad k).stake_pos i

lemma grain_pos (lead : h.Admits h.leads) (d : Day Z (Ax S)) (i) :
    0 < h.grain d i :=
  div_pos (purse_pos lead i) d.interest_pos

def pitches (o : h.Staff) (c : Cast Z) (k) : ∀ i, (h.hall k).Seat i → Singer.Pitch :=
  fun i x => o k i x (c.lead k)

structure Directory (o : h.Staff) (d : Day Z (Ax S)) where
  book (k) : (h.hall k).Roster d.reference
  lead : h.Admits h.leads
  read {c : Cast Z} : h.Admits c → Compact o d.book c → ∀ k, (book k).Uniform (pitches o c k)

lemma Directory.make (o : h.Staff) (d : Day Z (Ax S)) (lead : h.Admits h.leads) :
    Nonempty (Directory o d) := by
  choose book read using fun k => Hall.roster (o k) d.reference d.book.scale.book
  refine ⟨book, lead, ?_⟩
  intro c ad compact k
  exact read k _ (Badges.mem_atSlot.mp (ad k).spot).1 (compact k)

namespace Directory

variable {o : h.Staff} (W : Directory o d)

def seats (i) : Finset (h.Seat i) :=
  Fintype.piFinset fun k => ((W.book k).seats i).seats

def roll : Roll I where
  L i := ↥(W.seats i)

abbrev seat (i) (x : W.roll.L i) : h.Seat i := x.val

def scale (c : Cast Z) : Singer.Pitches W.roll.L Z :=
  fun i x k => pitches o c k i (W.seat i x k)

lemma chord (c : Cast Z) (i x k) :
    Theater.chord o i (W.seat i x) (c.lead k) = W.scale c i x k :=
  chord_lead o c i _ k

lemma seats_mass (i) :
    Fintype.card (W.roll.L i) * h.grain d i =
      (∏ k, (((W.book k).seats i).seats.card : ℝ) * stake r ((h.hall k).lead) i) /
        d.interest := by
  rw [Finset.prod_mul_distrib, mul_div_assoc]
  congr 1
  change (Fintype.card ↥(W.seats i) : ℝ) = _
  rw [Fintype.card_coe, seats, Fintype.card_piFinset, Nat.cast_prod]

lemma count : W.roll.Count U (h.grain d) (N.area * d.adjust) := by
  have lim := (tendsto_finsetProd Finset.univ (fun k _ =>
    (W.book k).mass d.ref_pos.le (W.lead k))).div_const d.interest
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    mul_div_assoc, d.ref_v_interest] at lim
  exact lim.congr' (Eventually.of_forall fun i => (W.seats_mass i).symm)

end Directory
end Theater

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
