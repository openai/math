module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Contact

/-!
# Coefficient descent

The lower dimensional problem determined by a section t of maximal
contact. For descent from mark m use the jets of orders j = 0 to m−1
with markings m−j; combine them with common mark m!.

We give a direct differential proof of equivalence. The coefficient
system itself needn't transform exactly as jets. We keep auxiliary
ideals K(j) that do transform exactly; they stay contained in jets,
and are related by a derivation transverse to the section. That is
enough both to test by restriction and to continue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

def big (m : ℕ+) : ℕ+ := ⟨_, Nat.factorial_pos m⟩
lemma big_one : big 1 = 1 := rfl

def copies (m : ℕ+) (j : ℕ) : ℕ := (big m:ℕ) / ((m:ℕ)-j)

lemma copies_mul {j : ℕ} (hj : j < m) :
    copies m j * ((m:ℕ)-j) = (big m:ℕ) :=
  Nat.div_mul_cancel (Nat.dvd_factorial (Nat.sub_pos_of_lt hj) (Nat.sub_le ..))

lemma copies_pos {j : ℕ} (hj : j < m) : 0 < copies m j := by
  have := (big m).pos
  rw [← copies_mul hj] at this
  exact Nat.pos_of_mul_pos_right this

namespace Problem

variable {K : ℕ → Ideal P.A} {q : Problem P (big m)} {t : P.A} {j : ℕ}

/-- Weighted sum with marking big m. -/
def combined (m : ℕ+) (K : ℕ → Ideal P.A) : Ideal P.A :=
  (Finset.range m).sup fun j => K j ^ copies m j

lemma pow_le_combined (hj : j < m) : K j ^ copies m j ≤ combined m K :=
  Finset.le_sup (f := fun j => K j ^ copies m j) (Finset.mem_range.mpr hj)

lemma combined_le_fil {H : Ideal P.A} (h : Flag H C) :
    combined m K ≤ fil H C (big m) ↔ ∀ j < (m:ℕ), K j ≤ fil H C ((m:ℕ)-j) := by
  simp only [combined, Finset.sup_le_iff, Finset.mem_range]
  exact forall₂_congr fun j hj => by rw [← copies_mul hj, h.pow_le_iff (copies_pos hj)]

lemma combined_one (K : ℕ → Ideal P.A) : combined 1 K = K 0 := by
  simp [combined, copies, big_one]

def coeff (p : Problem P m) (V : Ideal P.A) : Problem P (big m) where
  H := p.H ⊔ V
  I := (p.H ⊔ V) ⊔ combined m (fun j => jets p.H j p.I)
  le := le_sup_left

/-- Certificate that q still represents coefficient descent from p. -/
structure Expansion (p : Problem P m) (q : Problem P (big m)) where
  neat : Neat p.H
  neat' : Neat q.H
  t : P.A
  mem : t ∈ p.topJet
  eq : q.H = p.H ⊔ van t
  K : ℕ → Ideal P.A
  first : K 0 = p.I
  formula : q.I = q.H ⊔ combined m K
  sub : ∀ j < (m:ℕ), K j ≤ jets p.H j p.I
  diff : q.H ≠ ⊤ → ∃ δ : P.Diff, Logs δ p.H ∧ IsUnit (δ t) ∧
    ∀ (j : ℕ), j+1 < (m:ℕ) → DiffIn δ (K j) (K j ⊔ K (j+1))

def Expands (p : Problem P m) (q : Problem P (big m)) : Prop := Nonempty (Expansion p q)

lemma expands_coeff (h : Clean p.H c)
    (ht : t ∈ p.topJet) (hc : Clean (p.H ⊔ van t) (c+1)) :
    p.Expands (p.coeff (van t)) := by
  refine ⟨⟨h.neat,hc.neat,t,ht,rfl,fun j => jets p.H j p.I,rfl,rfl,fun j _ => le_rfl,?_⟩⟩
  intro ne
  obtain ⟨δ,hl,u⟩ := h.diff_section hc ne
  refine ⟨δ,hl,u.symm ▸ isUnit_one,fun j _ => ⟨le_sup_left, fun _ hx => ?_⟩⟩
  exact Submodule.mem_sup_right (by rw [jets_succ]; exact hl.mem_D hx)

namespace Expansion

variable (e : Expansion p q)
include e

lemma le : p.H ≤ q.H := le_sup_left.trans e.eq.ge

lemma sub_fil (a : p.Accept C) (hj : j < m) :
    e.K j ≤ fil p.H C ((m:ℕ)-j) :=
  (e.sub j hj).trans (jets_le_fil a.order j)

lemma accept (hc : Neat C) : p.Accept C ↔ q.Accept C := by
  constructor
  · intro a
    have le := e.eq.le.trans (sup_le a.le (van_le.mpr (a.topJet e.neat hc e.mem)))
    refine ⟨le,e.formula.le.trans (sup_le le_sup_left
      ((combined_le_fil ⟨e.neat', hc, le⟩).mpr fun j hj => ?_))⟩
    exact (e.sub_fil a hj).trans (fil_mono e.le le_rfl)
  · intro b
    by_cases ne : C = ⊤
    · exact ne ▸ p.accepts_top
    obtain ⟨δ,hl,u,hd⟩ := e.diff (proper_of_le b.le ne)
    have ht := van_le.mp (le_sup_right.trans (e.eq.ge.trans b.le))
    refine ⟨e.le.trans b.le,e.first.ge.trans (test_sequence_of_section hl u ht e.K
      (fun j hj _ hx => (hd j hj).send hx) ?_)⟩
    rw [← e.eq]
    exact (combined_le_fil (b.flag e.neat' hc)).mp
      (le_sup_right.trans (e.formula.ge.trans b.order))

lemma turn (a : p.Accept s.C) : (p.turn s).Expands (q.turn s) := by
  let K' (j : ℕ) := s.ctrl p.H ((m:ℕ)-j) (e.K j)
  have b := (e.accept s.neat).mp a
  have carries : s.Carries q.H (big m) (combined m e.K) (combined m K') := by
    apply Move.Carries.finset_sup
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← copies_mul hj]
    exact ((s.carries_ctrl (e.sub_fil a hj)).mono e.le).pow _
  have carries' : s.Carries q.H (big m) q.I (combined m K') :=
    carries.change (by rw [e.formula]; exact Same.add_left) (by rfl)
  obtain ⟨u,hu⟩ := s.exists_generator
  obtain ⟨t',ht',eq,he⟩ := a.contact_ratio e.neat e.mem hu
  rw [← e.eq] at he
  refine ⟨⟨neat_turn e.neat a, neat_turn e.neat' b, t', ht', he, K', ?_,
    carries'.ctrl_eq e.neat' b.le, ?_, ?_⟩⟩
  · unfold K'
    rw [e.first, Nat.sub_zero]
    rfl
  · intro j hj
    exact (s.ctrl_mono (e.sub j hj)).trans (s.ctrl_jets_le e.neat a.le a.order hj.le)
  · intro ne
    obtain ⟨δ,hl,hδ,hd⟩ := e.diff (s.proper_of_strict ne)
    obtain ⟨δ',hlift⟩ := s.lift hu δ
    have ht : van t' ≠ ⊤ := proper_of_le (le_sup_right.trans he.ge) ne
    refine ⟨δ', hlift.logs_strict hl, hlift.unit hδ eq (van_eq_top.not.mp ht), fun j hj => ?_⟩
    have hi := e.sub_fil a (j := j) (by omega)
    unfold K'
    rw [show (m:ℕ)-j = m-(j+1) + 1 by omega] at hi ⊢
    exact hlift.diffIn e.neat a.le hl hi (e.sub_fil a hj) (hd j hj)

end Expansion

namespace Expands

variable (h : p.Expands q)
include h

lemma accept (hc : Neat C) : p.Accept C ↔ q.Accept C :=
  h.some.accept hc

lemma turn (a : p.Accept s.C) : (p.turn s).Expands (q.turn s) :=
  h.some.turn a

lemma similar : Similar B p q := by
  refine Similar.coinduct (fun _ p q => p.Expands q) h ?_
  exact ⟨fun _ _ _ _ h _ _ hc => h.accept hc.neat, fun _ _ _ _ h _ _ _ _ _ a => h.turn a⟩

lemma ideal_one (hm : m = 1) : q.I = p.I := by
  subst m
  obtain ⟨e⟩ := h
  rw [e.formula, combined_one, e.first, e.eq]
  exact sup_eq_right.mpr (sup_le p.le (van_le.mpr e.mem))

lemma pure {W : Ideal P.A} (hp : p.Pure W) : q.Pure W := by
  have a := (h.accept hp.neat).mp hp.accept
  refine ⟨hp.neat, a.le, le_antisymm a.order (sup_le q.le ?_)⟩
  obtain ⟨e⟩ := h
  rw [e.formula, ← copies_mul m.pos, Nat.sub_zero, pow_mul']
  refine le_trans ?_ ((pow_le_combined m.pos).trans le_sup_right)
  rw [e.first, hp.eq]
  exact Ideal.pow_right_mono pow_le_fil _

lemma permit (hn : ¬ gentle) (hc : Neat C)
    (ok : q.Permitted B gentle C) : p.Permitted B gentle C :=
  (p.permitted_iff hn).mpr
    ⟨(h.accept hc).mpr ok.accept, fun hb ne W hp => ok.shield hb ne W (h.pure hp)⟩

lemma not_bad (hn : ¬ gentle) (hq : ¬ q.Bad B gentle) : ¬ p.Bad B gentle :=
  fun hp => hq ((q.bad_iff hn).mpr ((h.accept P.neat_m).mp hp.1))

end Expands

end Problem

end OAI.NumberTheory.Transcendence.Resolution
