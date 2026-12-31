module

public import OAI.Tactic.SAT.Check.Config
public import OAI.Tactic.SAT.Check.Seg

/-! # Clause databases -/

@[expose] public section
namespace OAI.Tactic.SAT.Check

open SIMD

/-- Key range (inclusive, compressed). -/
abbrev Range (c : Config) := BitVec c.width × BitVec c.width

/-- Clause descriptor (key range, goal bit). -/
abbrev Desc (c : Config) := Range c × Bool

/-- Literal, possibly bottom. -/
abbrev Atom (c : Config) := Bool × BitVec c.bits

def active (c : Config) (d : Desc c) (k : W) : Prop :=
  c.decode d.1.1 ≤ k ∧ k ≤ c.decode d.1.2

def eval (c : Config) (M : Model) (s : M.Slot) (a : Atom c) : Prop :=
  a.1 = false ∧ M.val s (a.2.setWidth 32)

def quant {α : Type} (goal : Bool) (P : α → Prop) : Prop :=
  if goal then ∃ s, P s else ∀ s, P s

/-- A clause database, with the clauses stored consecutively.
Each clause is represented by a non-empty run of atoms (using bottom
to represent an empty disjunction). -/
structure DB (c : Config) where
  size : Nat
  rows : Nat
  starts : Mask rows
  desc : Vec size (Desc c)
  atoms : Vec rows (Atom c)

namespace DB

variable {c : Config}

def Shape (d : DB c) : Prop := d.starts.Seg d.size

def ValidAt (d : DB c) (k : W) (M : Model) (u : Nat) : Prop :=
  active c (d.desc.read u) k →
    quant (d.desc.read u).2 fun s =>
      ∃ i, i < d.rows ∧ d.starts.group i = u ∧ eval c M s (d.atoms.read i)

def Valid (d : DB c) (k : W) (M : Model) : Prop :=
  ∀ u, u < d.size → d.ValidAt k M u

def empty (c : Config) : DB c := ⟨0, 0, ⟨0⟩, ⟨0⟩, ⟨0⟩⟩

def cat (d e : DB c) : DB c where
  size := d.size + e.size
  rows := d.rows + e.rows
  starts := d.starts.cat e.starts
  desc := d.desc.cat e.desc
  atoms := d.atoms.cat e.atoms

def keep (d : DB c) (s : Mask d.size) : DB c :=
  let t := s.expand d.starts
  let v := (d.starts.pair d.atoms).keep t t.count
  { size := s.count, rows := t.count, starts := v.fst,
    desc := d.desc.keep s s.count, atoms := v.snd }

def filter (d : DB c) : Option Nat → DB c
  | none => d
  | some m => d.keep ⟨m⟩

def checkCopy (d e : DB c) : Bool :=
  Nat.beq d.size e.size &&
  Nat.beq d.rows e.rows &&
  d.starts.matchesVec e.starts &&
  d.desc.matchesVec e.desc &&
  d.atoms.matchesVec e.atoms

/-- Check: all clauses ordinary, no bottom, and at the beginning
of each clause a pair of complementary literals. -/
def checkTaut (d : DB c) : Bool :=
  let l := d.atoms.snd
  let pair := (l.toggle d.starts).eq l.next
  d.desc.snd.not.all &&
  d.atoms.fst.not.all &&
  (d.starts.imp (pair.and d.starts.ends.not)).all

variable {d e : DB c} {k : W} {M : Model} {u : Nat}

theorem shape_empty : (empty c).Shape := ⟨by simp [empty], Vec.rank_zero⟩

theorem valid_empty : (empty c).Valid k M :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private theorem quant_mono {α : Type} {p q : α → Prop} {b : Bool}
    (h : ∀ a, p a → q a) : quant b p → quant b q := by
  unfold quant
  split
  · exact Exists.imp h
  · exact fun hp a => h a (hp a)

private theorem transfer {v : Nat} (h : d.desc.read u = e.desc.read v)
    (f : ∀ i, i < d.rows → d.starts.group i = u →
      ∃ j, j < e.rows ∧ e.starts.group j = v ∧ d.atoms.read i = e.atoms.read j) :
    d.ValidAt k M u → e.ValidAt k M v := by
  rw [ValidAt, h, ValidAt]
  intro hd ha
  refine quant_mono ?_ (hd ha)
  rintro s ⟨i, hi, hg, hv⟩
  obtain ⟨j, hj, hg', he⟩ := f i hi hg
  exact ⟨j, hj, hg', he ▸ hv⟩

/-! ## Concatenation -/

theorem shape_cat (hd : d.Shape) (he : e.Shape) : (d.cat e).Shape :=
  hd.cat he

private theorem cases_lt_add {i m n : Nat} (hi : i < m+n) :
    i < m ∨ ∃ j, j < n ∧ i = m+j := by
  by_cases h : i < m
  · exact .inl h
  · exact .inr ⟨i-m, by omega⟩

private theorem cat_left (hd : d.Shape) (he : e.Shape) (hu : u < d.size) :
    (d.cat e).ValidAt k M u ↔ d.ValidAt k M u := by
  have h : (d.cat e).desc.read u = d.desc.read u := Vec.read_cat_left hu
  refine ⟨transfer h ?_, transfer h.symm ?_⟩ <;> simp only [cat]
  · intro i hi hg
    rcases cases_lt_add hi with h | ⟨j, hj, rfl⟩
    · rw [Vec.group_cat_left h] at hg
      exact ⟨_, h, hg, Vec.read_cat_left h⟩
    · rw [Vec.group_cat_right hd he hj] at hg
      omega
  · intro i hi hg
    exact ⟨i, by omega, (Vec.group_cat_left hi).trans hg, (Vec.read_cat_left hi).symm⟩

private theorem cat_right (hd : d.Shape) (he : e.Shape) (hu : u < e.size) :
    (d.cat e).ValidAt k M (d.size+u) ↔ e.ValidAt k M u := by
  have h : (d.cat e).desc.read (d.size+u) = e.desc.read u := Vec.read_cat_right hu
  refine ⟨transfer h ?_, transfer h.symm ?_⟩ <;> simp only [cat]
  · intro i hi hg
    rcases cases_lt_add hi with h | ⟨j, hj, rfl⟩
    · rw [Vec.group_cat_left h] at hg
      have := hd.lt h
      omega
    · rw [Vec.group_cat_right hd he hj] at hg
      exact ⟨j, hj, Nat.add_left_cancel hg, Vec.read_cat_right hj⟩
  · intro i hi hg
    refine ⟨d.rows+i, by omega, ?_, (Vec.read_cat_right hi).symm⟩
    rw [Vec.group_cat_right hd he hi, hg]

def ValidFrom (d : DB c) (k : W) (M : Model) (t : Nat) : Prop :=
  ∀ u, t ≤ u → u < d.size → d.ValidAt k M u

theorem validFrom_cat (hd : d.Shape) (he : e.Shape) (h : e.Valid k M) :
    (d.cat e).ValidFrom k M d.size := by
  intro u hu hu'
  obtain ⟨v, hv, rfl⟩ := (cases_lt_add hu').resolve_left (Nat.not_lt_of_ge hu)
  exact (cat_right hd he hv).mpr (h v hv)

theorem valid_cat (hd : d.Shape) (he : e.Shape) :
    (d.cat e).Valid k M ↔ d.Valid k M ∧ e.Valid k M := by
  constructor
  · intro h
    exact ⟨fun u hu => (cat_left hd he hu).mp (h _ (Nat.lt_add_right _ hu)),
      fun u hu => (cat_right hd he hu).mp (h _ (Nat.add_lt_add_left hu _))⟩
  · rintro ⟨hd', he'⟩ u hu
    by_cases hd'' : u < d.size
    · exact (cat_left hd he hd'').mpr (hd' u hd'')
    · exact validFrom_cat hd he he' u (Nat.le_of_not_gt hd'') hu

/-! ## Filtering -/

private theorem selection (hd : d.Shape) (s : Mask d.size) :
    Vec.Selection d.starts s (s.expand d.starts) (d.keep s).starts where
  seg := hd
  count := rfl
  mem hi := by rw [Vec.read_expand hd hi]
  keep hi hp := by
    have h := Vec.rank_lt hi hp
    simp only [keep, Vec.read_fst h, Vec.read_keep hi hp h, Vec.read_pair hi]

private theorem valid_keep (hd : d.Shape) (s : Mask d.size) (h : d.Valid k M) :
    (d.keep s).Valid k M := by
  let t := s.expand d.starts
  have sel : Vec.Selection d.starts s t (d.keep s).starts := selection hd s
  intro u hu
  change u < s.count at hu
  obtain ⟨v, hv, hs, rfl⟩ := Vec.rank_surj hu
  refine transfer ?_ ?_ (h v hv)
  · exact (Vec.read_keep hv hs hu).symm
  · intro i hi hg
    have ht := (sel.mem hi).mpr (hg.symm ▸ hs)
    have hi' := Vec.rank_lt hi ht
    refine ⟨_, hi', by rw [sel.group hi ht, hg], ?_⟩
    unfold t at *
    simp only [keep, Vec.read_snd hi', Vec.read_keep hi ht hi', Vec.read_pair hi]

theorem filter_sound (hd : d.Shape) (h : d.Valid k M) (s : Option Nat) :
    (d.filter s).Shape ∧ (d.filter s).Valid k M := by
  cases s with
  | none => exact ⟨hd, h⟩
  | some m => exact ⟨(selection hd ⟨m⟩).output, valid_keep hd ⟨m⟩ h⟩

/-! ## Basic checks -/

private theorem read_match {n m i : Nat} {α : Type} [Codec α]
    {x : Vec n α} {y : Vec m α} (h : x.matchesVec y) (hn : n = m) (hi : i < n) :
    x.read i = y.read i := by
  subst m
  exact Vec.read_match h hi

theorem copy_sound (h : d.checkCopy e) (he : e.Valid k M) :
    d.Valid k M := by
  simp only [checkCopy, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hn, hm⟩, hs⟩, hd⟩, ha⟩ := h
  intro u hu
  refine transfer (read_match hd hn hu).symm ?_ (he u (hn ▸ hu))
  intro i hi hg
  have hi' : i < d.rows := hm ▸ hi
  refine ⟨i, hi', Eq.trans ?_ hg, (read_match ha hm hi').symm⟩
  exact congrArg (· - 1) (Vec.rank_congr fun j hj => read_match hs hm (by omega))

theorem taut_sound (hc : c.WF) (hd : d.Shape) (h : d.checkTaut) :
    d.Valid k M := by
  simp only [checkTaut, Bool.and_eq_true] at h
  obtain ⟨⟨hn, hb⟩, hp⟩ := h
  have atom {i} (hi : i < d.rows) : (d.atoms.read i).1 = false := by
    have := Vec.of_all hb hi
    rw [Vec.read_not hi, Vec.read_fst hi] at this
    exact Bool.eq_false_iff.mpr this
  intro u hu _
  have := Vec.of_all hn hu
  rw [Vec.read_not hu, Vec.read_snd hu] at this
  rw [quant, ite_eq_right this]
  intro s
  obtain ⟨i, hi, hs, hr⟩ := hd.start_exists hu
  have hg := (Vec.group_start hs).trans hr
  by_cases h : M.val s ((d.atoms.read i).2.setWidth 32)
  · exact ⟨_, hi, hg, atom hi, h⟩
  have := Vec.of_all hp hi
  rw [Vec.read_imp hi] at this
  specialize this hs
  rw [Vec.read_and, Vec.read_not hi, hd.not_end hi] at this
  obtain ⟨hf, hi', hg'⟩ := this
  refine ⟨_, hi', hg'.trans hg, atom hi', ?_⟩
  rw [Vec.read_eq hi, Vec.read_toggle hi, ite_eq_left hs, Vec.read_next,
    Vec.read_snd hi, Vec.read_snd hi'] at hf
  rw [← hf, Config.flip_setWidth hc, M.neg]
  exact h

end DB

end OAI.Tactic.SAT.Check
