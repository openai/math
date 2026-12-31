module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Mariner
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bass

/-!
# Sailing to anchor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open MGL Tags.String Gale Wall
open Rig (mark Majorant Separated sun Ledger Writable Ball)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : l.Raft} {z : S.Timbre p}

local notation "Label" => AutoSpace S.n F

open Mast (Tested Tests Traced bass)
open Rig (levels Via)

variable {u : a.mast.U z} {N : ℕ} {C : ℝ}

private lemma tickets {e : Label} (he : e ∈ levels S N)
    {r floor b} (hr : 0 < r) (tests : Tests u N r C) (room : b ≤ r)
    (eqn : ∀ x, a.Moored N x → bass u e x = floor) :
    Tickets (a := a) N u e floor C b := by
  constructor
  · intro x hx
    rw [← eqn x hx]
    exact (show Tested u N C from ⟨r, hr, tests⟩).bass_le_self he hx.bound
  · rintro toll le X y t ⟨g, h, harbor, size, zero⟩ moor
    have vals : y = fun s => g.strings s () := funext fun s => (h s).symm
    subst y
    exact tests.arc e he X g toll (le.trans room) harbor size (fun s => (moor s).bound) t zero

variable [HaveLocale] [MatchAPI]

private lemma launch (strong : S.Strong p) (hull : a.Hull N)
    {A : l.Helm → Set Label} (shore : a.Shore A) (cage : ∀ w, A w ⊆ levels S N)
    (hC : 0 ≤ C) (tested : Tested u N C) (traced : Traced u N)
    {w : l.Helm} (high : w.High) {d} (start : d ∈ A w)
    {floor} (base : bass u d (a.root z) = floor)
    {T} (pos : 0 < T) :
    ∃ e ∈ levels S N, Via l d e ∧ bass u e (a.root z) = floor ∧
    ∃ y : a.String z, Synch T (a.root z) y ∧ u e y ≤ floor + (8*S.fund p C)*T := by
  obtain ⟨r, hr, tests⟩ := id tested
  obtain ⟨h, hpos, small, room, clear⟩ := sailing_room z r T hr pos
  have eqn {w e} (he : e ∈ A w) {x : a.String z} (hx : a.Moored N x) :
      bass u e x = bass u e (a.root z) :=
    traced _ (cage w he) _ _ hx.bound (root_moored hull).bound (moored_spirit hx)
  let m : Manifest (a := a) u C floor := {
    strong
    N
    hull
    hC
    h
    pos := hpos
    clear
    A
    live := {e | Via l d e ∧ bass u e (a.root z) = floor}
    shore
    tickets := fun v _ he => tickets (cage v he.2) hr tests room
      (fun _ hx => (eqn he.2 hx).trans he.1.2)
    shift := tested.shift
    transfer := by
      intro v v' e he j he' x hx hx'
      exact ⟨he.1.1.move j, (eqn he' hx').symm.trans
        ((tested.shift_bass e x j).trans ((eqn he.2 hx).trans he.1.2))⟩
  }
  have seed : bass u d (a.root z) < floor + S.fund p C * h :=
    base.trans_lt (lt_add_of_pos_right _ (mul_pos (S.fund_pos p hC) hpos))
  obtain ⟨x, ⟨_, pos', close⟩, low⟩ := Mast.pick_bass seed
  have live : d ∈ m.live ∩ m.A w := ⟨⟨.refl .., base⟩, start⟩
  obtain ⟨v, e, he, y⟩ := m.land (m.journey high live pos' close low.le) small
  exact ⟨e, cage v he.2, he.1.1, he.1.2, y⟩

def Anchorage (a : l.Raft) (k N : ℕ) : Prop :=
  (∀ z, (a.root z).Bounded N) ∧
  ∀ {z C} (u : a.mast.U z), 0 ≤ C → Tested u N C → Traced u N →
    ∀ d ∈ levels S k, ∀ x : a.String z, x.Bounded k → ∀ T > 0,
    ∃ e ∈ levels S N, Via l d e ∧ bass u e (a.root z) = bass u d x ∧
    ∃ y : a.String z, Synch T (a.root z) y ∧ u e y ≤ bass u d x + (8*S.fund p C)*T

theorem anchor (strong : S.Strong p)
    (masq : a.mast.Masquerade) (reefs : a.Reefs)
    (k : ℕ) : ∃ N ≥ k, a.Anchorage k N := by
  obtain ⟨n, hn⟩ := a.hull
  obtain ⟨m, hm, start⟩ := masq.relabel (max n k)
  obtain ⟨w, high⟩ := Helm.exists_high (l := l)
  obtain ⟨A, K, shore, into, hK, cage⟩ := reefs _ ((levels S).isCompact m) w
  obtain ⟨i, hi⟩ := (levels S).exists_superset_of_isCompact hK
  let N := max m i
  have le : m ≤ N := le_max_left ..
  have hull := hn N (by omega)
  have sub v : A v ⊆ levels S N :=
    Set.Subset.trans (cage v) (Set.Subset.trans hi ((levels S).subset (le_max_right ..)))
  refine ⟨N, by omega, fun z => (root_moored hull).bound, ?_⟩
  intro z C u hC tested traced d hd x hx T pos
  have up : k ≤ max n k := le_max_right ..
  obtain ⟨e, he, via, base⟩ := start u (traced.weaken le) (tested.weaken le) d
    ((levels S).subset up hd) x (a.root z) (hx.weaken (by omega))
    (root_moored (hn _ (le_max_left ..))).bound
  obtain ⟨e', he', via', out⟩ :=
    launch strong hull shore sub hC tested traced high (into he) base pos
  exact ⟨e', he', via.trans via', out⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
