module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Tack
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Prefix

/-!
# Sailing a neutral shape

We fix a cut for each absolute factor, getting two blocks there (possibly
empty) in the word; and a toric solution, with steps sorted for the first
block, reverse-sorted for the second.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Tori Escape Bands Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

structure Raft (l : S.Scope p) where
  shape : S.QuakeShape
  side : Bool
  neutral : Neutral l.perm (shape.profile side).word
  cut : S.Emb → (shape.profile side).Vertex
  c : S.Leg → Cochar S.n S.Emb
  D : Cochar S.n S.Emb
  slope (r : S.Leg) :
    c r = (shape.step r).eta
      (decide (((shape.arr side).legEquiv.symm r).succ ≤ cut (shape.step r).factor))
  degree : GoodD l.perm c D
  bound (e j) : |D e j| ≤ (Fintype.card S.Leg : ℤ)
  lee (e) : (∀ r, l.above (shape.step r).factor ≠ l.above e) → D e = 0

namespace Raft

variable (a : l.Raft)

abbrev arr := a.shape.arr a.side
abbrev profile := a.arr.profile
abbrev cue (z : S.Timbre p) : l.Quake := ⟨a.shape, z⟩
abbrev tags (z) := (a.cue z).tags a.side
abbrev String (z) := (a.tags z).String

lemma fits : l.Fits a.shape a.c a.D :=
  ⟨fun i => by rw [a.slope]; exact Step.matches_eta (a.shape.rank_one _) _, a.degree⟩

attribute [local instance] diagLaw

def root (z) : a.String z :=
  Tori.string _ _ _ _ _ ((a.cue z).fit_string a.fits _) (castStave 1 _)

lemma root_synch {z w} {t} (h : TagSynch t z w) : Synch t (a.root z) (a.root w) :=
  synch_string a.fits 1 a.side h

def lo (r : l.Tack) : a.profile.Vertex := if r.i then 0 else a.cut r.e
def hi (r : l.Tack) : a.profile.Vertex := if r.i then a.cut r.e else Fin.last _

lemma lo_le (r) : a.lo r ≤ a.hi r := by
  unfold lo hi
  split
  · exact Fin.zero_le _
  · exact Fin.le_last _

def On (r : l.Tack) (v : a.profile.Vertex) : Prop := a.lo r ≤ v ∧ v ≤ a.hi r

lemma on_lo (r) : a.On r (a.lo r) := ⟨le_rfl, a.lo_le _⟩
lemma on_hi (r) : a.On r (a.hi r) := ⟨a.lo_le _, le_rfl⟩

lemma on_cover (v e) : ∃ i, a.On ⟨e, i⟩ v :=
  (le_total v (a.cut e)).elim
    (fun h => ⟨_, show a.On ⟨_, true⟩ _ from ⟨Fin.zero_le _, h⟩⟩)
    (fun h => ⟨_, show a.On ⟨_, false⟩ _ from ⟨h, Fin.le_last _⟩⟩)

/-- Block of an edge in absolute factor e. -/
def lane (e : S.Emb) (i : a.profile.Leg) : Bool := decide (i.succ ≤ a.cut e)

lemma lane_iff (r : l.Tack) (i) :
    a.lane r.e i = r.i ↔ a.lo r ≤ i.castSucc ∧ i.succ ≤ a.hi r := by
  rcases r with ⟨_, _|_⟩ <;>
    simp [lane, lo, hi, Fin.le_def]

lemma on_cast {r : l.Tack} {i} (h : a.lane r.e i = r.i) : a.On r i.castSucc := by
  rw [lane_iff] at h
  exact ⟨h.1, Fin.castSucc_lt_succ.le.trans h.2⟩

lemma on_succ {r : l.Tack} {i} (h : a.lane r.e i = r.i) : a.On r i.succ := by
  rw [lane_iff] at h
  exact ⟨h.1.trans Fin.castSucc_lt_succ.le, h.2⟩

lemma block_ind (r : l.Tack) {P : a.profile.Vertex → Prop}
    (base : P (a.lo r))
    (step : ∀ i, a.lane r.e i = r.i → P i.castSucc → P i.succ)
    {v} (h : a.On r v) : P v := by
  induction v using Fin.induction with
  | zero => rwa [← le_antisymm h.1 (Fin.zero_le _)]
  | succ i ih =>
    rcases h.1.eq_or_lt with e|lt
    · rwa [← e]
    have er : a.lane r.e i = r.i := (a.lane_iff ..).mpr
      ⟨(Nat.le_of_lt_succ lt : (a.lo r).val ≤ i.val), h.2⟩
    exact step i er (ih (a.on_cast er))

abbrev step (i : a.profile.Leg) : Step S.n S.Emb := a.profile.word.get i

lemma rank (i) : (a.step i).rank = 1 := by
  rw [step, a.arr.word_get]
  exact a.shape.rank_one _

def bank (i : a.profile.Leg) : Bool := a.lane (a.step i).factor i

lemma c_leg (i) : a.c (a.arr.legEquiv i) = (a.step i).eta (a.bank i) := by
  rw [a.slope, bank, lane, step, a.arr.word_get]
  rw [Equiv.symm_apply_apply]

def spot (v : a.profile.Vertex) : Cochar S.n S.Emb :=
  color a.c a.D (passed a.arr v)

lemma spot_last : a.spot (Fin.last _) = -a.D := by simp [spot, color]

lemma spot_zero : a.spot 0 = shift l.perm (a.spot (Fin.last _)) := by
  rw [a.spot_last, map_neg, a.degree, spot, passed_zero, color]
  simp [sub_eq_add_neg, add_comm]

lemma spot_succ (i : a.profile.Leg) :
    a.spot i.succ = a.spot i.castSucc + (a.step i).eta (a.bank i) := by
  rw [← a.c_leg]
  simpa [vertex, spot, color] using
    congrArg Multiplicative.toAdd
      (vertex_succ a.arr (fun r => Multiplicative.ofAdd (a.c r))
        (Multiplicative.ofAdd (-a.D)) i)

lemma abs_spot (v e j) :
    |a.spot v e j| ≤ 2 * (Fintype.card S.Leg : ℤ) := by
  simp only [spot, color, Pi.sub_apply, Finset.sum_apply, Pi.neg_apply, two_mul]
  refine (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact a.bound ..)
    ((Finset.abs_sum_le_sum_abs ..).trans ?_))
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => ?_) ?_
  · rw [a.slope i]
    classical
    rw [Step.eta_turn]
    split
    · split <;> decide
    · decide
  · simp
    exact Finset.card_le_univ _

lemma spot_lee (v e) (h : ∀ r, l.above (a.shape.step r).factor ≠ l.above e) :
    a.spot v e = 0 := by
  simp only [spot, color, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, a.lee e h, neg_zero]
  rw [Finset.sum_eq_zero, sub_zero]
  intro i _
  have ne : (a.shape.step i).factor ≠ e := fun eq => h i (congrArg _ eq)
  rw [a.slope]
  funext j
  simp [Step.eta, ne]

def seat (r : l.Tack) := a.spot (a.lo r) r.e

lemma seat_aft (r) : a.seat r = a.spot (a.hi r.aft) r.aft.e := by
  rcases r with ⟨_, _|_⟩
  · rfl
  · simp [seat, lo, hi, Tack.aft, a.spot_zero, shift_apply]

end Raft

def Tack.high (r : l.Tack) : Fin S.n := if r.i then 0 else Fin.rev 0

lemma Tack.high_strict (r : l.Tack) {j} (h : j ≠ r.high) :
    (std S.n r.i).wt j < (std S.n r.i).wt r.high := by
  replace h : j.val ≠ r.high.val := fun e => h (Fin.ext e)
  rcases r with ⟨_, _|_⟩ <;> simp [wt_std, high, Fin.rev] at * <;> split_ifs <;> omega

lemma Raft.hi_le (a : l.Raft) (r : l.Tack) {j} (h : j ≠ r.high) :
    a.spot (a.hi r) r.e j ≤ a.seat r j := by
  refine a.block_ind r (P := fun v => a.spot v r.e j ≤ a.seat r j) le_rfl ?_ (a.on_hi r)
  intro i hi ih
  classical
  rw [a.spot_succ, Pi.add_apply, Pi.add_apply, Step.eta_turn]
  refine (add_le_of_nonpos_right ?_).trans ih
  split
  · rename_i hit
    split
    · rename_i down
      obtain ⟨eq, hit⟩ := hit
      rw [a.rank, Step.turnIndex, Raft.bank, ← eq, hi, down] at hit
      apply (h _).elim
      apply Fin.ext
      rcases r with ⟨_, _|_⟩ <;>
        simp [Fin.rev, Tack.high] at hit ⊢ <;> omega
    · decide
  · exact le_rfl

/-- Existing arranged geometry. -/
def Rig.raft (a : l.Rig) : l.Raft where
  shape := a.shape
  side := a.side
  neutral := a.neutral
  cut _ := a.pivot
  c := a.c
  D := 0
  slope r := by
    obtain ⟨i, rfl⟩ := a.arr.legEquiv.surjective r
    rw [Equiv.symm_apply_apply]
    change (a.shape.step _).eta (a.block i) = _
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [a.block_iff, Rig.lo, Rig.hi]
  degree := a.fits.degree
  bound _ _ := by simp
  lee _ _ := rfl

lemma Rig.root_raft (a : l.Rig) (z) : a.raft.root z = a.center z := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
