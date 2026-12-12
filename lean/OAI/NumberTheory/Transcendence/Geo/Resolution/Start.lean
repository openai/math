module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Bound
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Contact
import OAI.NumberTheory.Transcendence.Geo.Resolution.Order

/-!
# The initial center

Eventually the jet ideal is either the subspace ideal or the unit ideal.
This stabilization is open and, for sufficiently high jet level, transfers
across similarity. At a common such level the jet ideal is a well-defined
permissible center, and the transforms over it have bounded order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

variable {r : ℕ}

def start (p : Problem P m) (r : ℕ) : Ideal P.A := jets p.H r p.I

def Ready (p : Problem P m) (r : ℕ) : Prop := p.start r = p.H ∨ p.start r = ⊤

lemma le_start : p.H ≤ p.start r := p.le.trans le_jets

lemma start_proper (h : Neat p.H) :
    p.start r ≠ ⊤ ↔ p.H ≠ ⊤ ∧ p.I ≤ fil p.H P.m (r+1) := by
  constructor
  · intro ne
    have hh := proper_of_le le_start ne
    exact ⟨hh,(h.flag_m hh).detect_order.mpr (le_m ne)⟩
  · rintro ⟨ne,hp⟩
    exact le_m_iff.mp ((h.flag_m ne).detect_order.mp hp)

lemma start_eq (h : Neat p.H) (le : p.I ≤ p.H) : p.start r = p.H :=
  le_antisymm ((Flag.detect_order ⟨h,h,le_rfl⟩).mp (le.trans le_fil)) le_start

lemma exists_ready (h : Neat p.H) : ∃ r, p.Ready r := by
  by_cases hp : p.I ≤ p.H
  · exact ⟨0,.inl (start_eq h hp)⟩
  obtain ⟨r,g⟩ := exists_grade P.proper hp
  refine ⟨r,.inr (by_contra fun ne => g.not_le ((start_proper h).mp ne).2)⟩

namespace Ready

variable (hr : p.Ready r)
include hr

lemma mono (h : Neat p.H) {r' : ℕ} (le : r ≤ r') : p.Ready r' := by
  rcases hr with a|a
  · exact .inl (start_eq h (le_jets.trans a.le))
  · exact .inr (top_unique (a.ge.trans (jets_step le)))

lemma fits (h : Fits B F p.H c) : Fits B F (p.start r) c := by
  rcases hr with a|a
  · rwa [a]
  · rw [a]; exact fits_top h.labels

lemma center (h : Fits B F p.H c) : B.Center F (p.start r) := ⟨_,hr.fits h⟩

lemma permit (h : Neat p.H) : p.Permitted B gentle (p.start r) := by
  rcases hr with e|e
  · have le : p.I ≤ p.H := le_jets.trans e.le
    have a : p.Accept p.H := ⟨le_rfl, le.trans le_fil⟩
    rw [e]
    exact ⟨a, fun _ _ _ hp => le_antisymm hp.le (hp.le_of_accept a h),
      fun ne => ⟨a.hit ne, fun _ => le.trans (le_sup_left.trans le_fil)⟩⟩
  · rw [e]; exact p.permits_top

lemma accept : p.Accept (p.start r) := by
  rcases hr with e|e
  · rw [e]; exact ⟨le_rfl, le_jets.trans (e.le.trans le_fil)⟩
  · rw [e]; exact p.accepts_top

lemma transfer {q : Problem P m} (h : Fits B F p.H c) (h' : Fits B F q.H c)
    (sim : Similar B p q) (large : (m:ℕ) ≤ r) :
    q.Ready r ∧ p.start r = q.start r := by
  by_cases e : p.start r = ⊤
  · have eq : q.start r = ⊤ := by
      by_contra ne
      obtain ⟨nq,g⟩ := (start_proper h'.neat).mp ne
      have a : q.Hit := ⟨le_m nq, g.trans (fil_anti (large.trans (Nat.le_succ _)))⟩
      have b := sim.hit.mpr a
      exact (start_proper h.neat).mpr
        ⟨b.proper,(sim.order_iff h h' B.center_max b _).mpr g⟩ e
    exact ⟨.inr eq,e.trans eq.symm⟩
  · have b := (sim.accept (hr.center h)).mp hr.accept
    have eq := h'.clean.eq_of_le (hr.fits h).clean b.le e
    have eq' := start_eq (r := r) h'.neat (b.sub.trans eq.ge)
    exact ⟨.inl eq', (eq'.trans eq).symm⟩

lemma start_bound (h : Fits B F p.H c) (x : Cross B B' s S) (e : p.start r = s.C) :
    (p.turn s).Bound B' F c 0 r := by
  refine bound_zero (fit_turn h x (e ▸ hr.accept)) (fun hit high => ?_)
  have ne : s.strict p.H ≠ ⊤ := hit.proper
  rcases hr with hh|hh
  · exact ne (by rw [← hh, e, s.strict_center])
  · have hs := e.symm.trans hh
    apply (start_proper h.neat).mpr _ hh
    refine ⟨s.proper_of_strict ne, ?_⟩
    change s.ctrl p.H m p.I ≤ fil (s.strict p.H) _ _ at high
    rw [s.strict_passive hs] at ne high
    exact s.order_le_passive hs h.neat ne (s.map_le_ctrl.trans high)

end Ready

end Problem

end OAI.NumberTheory.Transcendence.Resolution
