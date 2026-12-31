module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Yacht
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Chest

/-!
# One-tack game
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open MGL Tags.String Gale Wall
open Rig (mark Majorant Separated sun Ledger Writable Ball)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : l.Raft} {z : S.Timbre p}

local notation "Label" => AutoSpace S.n F
/-- Terms for arc tests used on a journey. -/
def Tickets (N : ℕ) (u : Label → a.String z → ℝ) (e : Label)
    (floor C budget : ℝ) : Prop :=
  (∀ x, a.Moored N x → floor ≤ u e x) ∧
  ∀ {toll : ℝ}, toll ≤ budget → ∀ X y t, Ride X y t toll N →
    (∀ s, a.Moored N (y s)) → Majorant X (fun s => u e (y s)) t (C*toll)

structure Manifest (u : Label → a.String z → ℝ) (C floor : ℝ) where
  strong : S.Strong p
  N : ℕ
  hull : a.Hull N
  hC : 0 ≤ C
  h : ℝ
  pos : 0 < h
  clear : Clear z (S.octaveWind p * h)
  A : l.Helm → Set Label
  live : Set Label
  shore : a.Shore A
  tickets (w e) : e ∈ live ∩ A w → Tickets N u e floor C (S.octaveWind p * h)
  shift (e x) (j : l.J) : u (mark e j) ((a.cue z).shift j⁻¹ x) = u e x
  transfer {w w' e} (he : e ∈ live ∩ A w) (j : l.J) (he' : mark e j ∈ A w')
    {x} (hx : a.Moored N x) (hx' : a.Moored N ((a.cue z).shift j⁻¹ x)) :
    mark e j ∈ live

namespace Manifest

variable {u : AutoSpace S.n F → a.String z → ℝ} {C floor : ℝ} (m : Manifest u C floor)
  {e : AutoSpace S.n F} {x : a.String z}
  {w : l.Helm} {b : l.Turn}

private lemma prune (Q : ℕ) (hp : (2:ℝ) ≤ Q)
    {q : Finset (K p)} {T₀ : K p} (sep : Separated q T₀)
    (many : Q / 2 ≤ (q.card:ℝ)) :
    ∃ q' ⊆ q, Separated q' T₀ ∧ (Q:ℝ) ≤ 2*q'.card ∧ (q'.card:ℝ) ≤ Q := by
  obtain ⟨q', sub, eq⟩ := Finset.exists_subset_card_eq
    (min_le_left q.card Q)
  have upper : (q'.card:ℝ) ≤ Q := by rw [eq]; exact_mod_cast min_le_right ..
  have lower : (Q:ℝ) ≤ 2*q'.card := by
    rw [eq]
    cases min_choice q.card Q <;> rename_i h <;> rw [h] <;> linarith
  have pos : 0 < (q'.card:ℝ) := by linarith
  exact ⟨_, sub, ⟨Finset.card_pos.mp (by exact_mod_cast pos),
    fun _ h => sep.bound _ (sub h), fun h i => sep.sep (sub h) (sub i),
    sep.start, fun _ h => sep.apart _ (sub h)⟩, lower, upper⟩

private def logbook (u : Label → a.String z → ℝ) (C floor : ℝ)
    (e : Label) (b : l.Turn) (n : ℕ) (d : b.k.Keys → Rig.WI p) : Prop :=
  ∃ x : a.String z, a.Stowed b n (hoist d) x ∧ u e x - floor ≤ b.purse C (b.now n)

variable [MatchAPI]

private lemma writable (eq : b.h = m.h) (he : e ∈ m.live ∩ m.A b.w) :
    Writable (b.k.fieldSize / 2) b.reach S.digits (logbook u C floor e b) := by
  rintro n hn d ⟨x, st, low⟩ τ q sep many
  obtain ⟨q', sub, sep', many, few⟩ := prune _ b.k.size_two sep many
  have pos := b.reach_pos
  have wind := b.yardage_pos
  obtain ⟨g⟩ := sun sep' wind pos (L' := 2*b.yardage) (R' := 2*b.reach)
    (by linarith) (by linarith)
  obtain ⟨y, ride, center, ports, out⟩ := digit g m.hull many few (by positivity)
    (b.budget _) (m.clear.mono (by rw [← eq]; exact b.clear_arc _)) hn st
  have price := m.tickets _ _ he
  obtain ⟨t, ⟨v, hv, ht⟩, cost⟩ := g.pick
    (price.2 (by rw [← eq]; exact b.toll_le) _ _ _ ride ports)
    (fun t _ _ => price.1 _ (ports t))
    (half_pos (mul_pos (S.coin_pos p m.hC) b.μpos))
  rw [center] at cost
  let s : Ball p := ⟨t g.T, g.small_leg hv ht⟩
  exact ⟨s, ⟨v, sub hv, ht⟩, y t, out t ⟨v, hv, ht⟩ s rfl, cost.le.trans
    (b.burn_tick (by linarith [b.k.size_two]) m.hC (b.now_le hn.le) low)⟩

def Embarked (w : l.Helm) (P : l.Pass) (D : Finset l.Tack) : Prop :=
  ∃ e ∈ m.live ∩ m.A w, ∃ x,
    a.Box x (P.report D) (P.aux (tick D)) ∧
    u e x - floor ≤ P.purse C (tick D)

omit [MatchAPI] in
private lemma port {P : l.Pass} {D} (h : a.Box x (P.report D) (P.aux (tick D))) :
    a.Moored m.N x := by
  have depth : 0 < min P.slip (P.aux (tick D)) := lt_min P.slip_pos (P.aux_pos _)
  have close := a.box_uniform.mp (h.mono
    (fun r => (min_le_left ..).trans (P.slip_report D r)) (min_le_right ..))
  exact a.moored m.hull ((close.lat _).symm.red depth)

theorem game (b : l.Turn) (eq : b.h = m.h)
    (start : m.Embarked b.w b.toPass b.D) :
    m.Embarked (b.w.push b.k) b.toPass b.more := by
  obtain ⟨e, he, x, box, low⟩ := start
  obtain ⟨G, g, push⟩ := m.shore _ _ b.here e he.2
  obtain ⟨d, st⟩ := a.board b box
  obtain ⟨_, ⟨s, hs, rfl⟩, f, ⟨y, h, cost⟩, fit⟩ := g.fit
    (m.writable eq he) ⟨fun i => d i (), x, st, low⟩
  change a.Stowed b b.k.taps (hoist f) y at h
  have clear : Clear z (S.swing * b.d) :=
    m.clear.mono (by rw [← eq]; exact b.clear_goal)
  have old := h.moored m.hull (clear.mono
    ((b.slip_report b.D b.k).trans (b.report_le ..)))
  have agree : Gauge.Congr (Rig.dust p b.reach S.digits) (hoist f).u s.dial.u := by
    rw [Escape.Bands.Strip.congr_u]
    exact fun i _ => fit i
  have sent := h.disembark clear agree _ (a.rowlock_port b.w b.here s)
  refine ⟨_, ⟨m.transfer he _ (push s hs) old (m.port sent), push s hs⟩, _, sent, ?_⟩
  rw [m.shift, ← b.end_tick]
  exact cost

end Manifest
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
