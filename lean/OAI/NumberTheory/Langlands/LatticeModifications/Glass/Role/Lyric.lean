module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.SongLine

/-!
# One slot, one letter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Crystal.Singer

variable {X : Role U r} {b : Audio f C P v}
  {D : Program} {n : ℕ}

/-- The root tag is used for passive drift when there is a faster voice. -/
structure Lyric (X : Role U r) (b : Audio f C P v) (N : Plinth r.v k)
    (D : Program) (n : ℕ) (a : Badge) where
  pitch : ℕ → ∀ i, Pass N i → Pitch
  line : ℕ → X.Line b N
  stone : Amber X b 0
  well {p : BandPitch N} (j) : (∀ i m, p i m a = pitch j i m) → PlaysWell D n p (line j)
  -- always used with e
  quiet (e : Plays X.A k) (j) : Still (stone.wax e N) D.H n (line j 0 0)
  sing (e : Plays X.A k) : Tempo r U N X.A a →
    ∀ p : ℕ → BandPitch N, (∀ j i m, p j i m a = pitch j i m) →
      SongLine e a D n p line

/-- Pull out one letter. -/
def solo (a : Badge) (T : ℝ → ℝ → X.Tag b N) : X.Line b N :=
  fun t x => T (t a) (x a)

lemma face_solo (atom : X.A = {a}) (b : Audio f C P v) (pad i) (t : Tint) :
    X.face b pad i t = pad * X.cash b (cheap a (t a)) i := by
  rw [face, atom, Finset.card_singleton, pow_one, X.cash_scale b t,
    X.cash_scale b (cheap _ _)]
  simp [factor, atom, cheap]

lemma solo_well (atom : X.A = {a}) (T : ℝ → ℝ → X.Tag b N) (p : BandPitch N)
    (ok : On N U n fun i m => ∀ t,
      Plucked (fun x => T t x i m) (D.pad * X.cash b (cheap a t) i) (p i m a) ∧
      ∀ x, Killed (v.width i * D.H) (T t x i m).obj) :
    PlaysWell D n p (solo a T) := by
  unfold PlaysWell
  filter_upwards [ok] with i hi m hm
  unfold Quotes
  rw [atom]
  exact Ballot.single (fun t x => T t x i m) (fun _ => (hi m hm _).2)
    (fun t => by rw [face_solo atom]; exact (hi m hm _).1)

section raw
variable {C' : Ac} [Abel C'] [TauDepth C'] [Measured C'] [LocalCore C']
  {X : C'}

omit [GenericKit] [VelocityKit] in
lemma plucked_const (x : Sb X) {s : ℝ} (hp : 0 ≤ s) {p : Pitch}
    (cap : ∀ t, _root_.OAI.NumberTheory.Langlands.LatticeModifications.rate x ≤ s * p.atGap t) :
    Plucked (fun _ => x) s p where
  anti := antitone_const
  cap := cap
  diff le := by
    have hz : x.proj.push x = ⊥ := by
      apply bot_unique
      rw [Mor.push_le_iff]
      simp
    rw [hz, rate_bot]
    exact mul_nonneg hp (sub_nonneg.mpr (p.anti le))

omit [GenericKit] [VelocityKit] in
lemma plucked_bot {s : ℝ} (hp : 0 ≤ s) (p : Pitch) :
    Plucked (fun _ => (⊥ : Sb X)) s p :=
  plucked_const _ hp (fun _ => by rw [rate_bot]; exact mul_nonneg hp (p.nonneg _))

end raw

def stillPitch : Pitch where
  atGap _ := 1
  anti := antitone_const
  nonneg _ := zero_le_one
  le_one _ := le_rfl

lemma wax_lyric (atom : X.A = {a}) (e : Plays X.A k)
    (d : Amber X b 0) (mute : ¬ Tempo r U N X.A a) (D : Program) (n : ℕ) :
    Nonempty (Lyric X b N D n a) := by
  let T := (d.wax e N).rub D.H
  let S (t _ : ℝ) : X.Tag b N := if t = 0 then T else fun _ _ => ⊥
  refine ⟨{
    pitch := fun _ _ _ => stillPitch
    line := fun _ => solo a S
    stone := d
    well := ?_
    quiet := ?_
    sing := fun _ h => (mute h).elim
  }⟩
  · intro p j hp
    apply solo_well atom
    filter_upwards [d.g.fee D.Hpos.le n D.pad_gt] with i hi m hm t
    have dp := (one_pos.trans D.pad_gt).le
    by_cases ht : t = 0
    · subst t
      specialize hi _ (Pass.seatTier e hm)
      simp only [S, ite_eq_left rfl]
      rw [hp, show cheap a 0 = 0 from Pi.single_zero _]
      refine ⟨plucked_const _ (mul_nonneg dp (cash_pos ..).le) (fun t => ?_), fun _ => hi.killed⟩
      rw [show stillPitch.atGap _ = 1 from rfl, mul_one]
      exact hi.le
    · simp only [S, ite_eq_right ht]
      exact ⟨plucked_bot (mul_nonneg dp (cash_pos ..).le) _, fun _ => killed_cut_iff.mpr bot_le⟩
  · intro _ j
    rw [show solo a S 0 0 = T from ite_eq_left rfl]
    exact ⟨fun h hh => d.rate e _ hh _, d.rate e _ D.Hpos.le _,
      .of_forall fun _ _ _ => le_rfl, fun ε he => .of_forall fun i _ _ =>
        (gap_self _).le.trans (mul_nonneg he.le (mul_nonneg (v.width_pos i).le (buck_pos ..).le))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
