module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Take
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.VoiceCap
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall.Concert

/-!
# Replay to a hall
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands Combinatorics.Langlands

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
open scoped Classical

abbrev Tickets (X : Role U r) (b : Audio f C P v) (L : I → Type) :=
  ∀ i, L i → X.ReelCell b i

abbrev Pitcher (L : I → Type) := ∀ i, L i → Badge → Pitch

def Voted (D : Program) {X : Role U r} {b : Audio f C P v} {L}
    (tickets : X.Tickets b L) (pitch : Pitcher L) :=
  ∀ᶠ i in U.f, ∀ s, X.Quotes b D.pad D.H i (pitch i s) (tickets i s)

variable {X : Role U r} {b : Audio f C P v} {z : Dance S} {h : Hall N v z} {D : Program}

abbrev air (T : X.Line b N) (h : Hall N v z) : X.Tickets b h.Seat :=
  fun i s t g => T t g i (h.pass i s)

def replay (T : X.Line b N) (h : Hall N v z) : X.Tickets b h.Seat :=
  fun i s t g => if h.openSeat i s then air T h i s t g else ⊥

abbrev singlePitch (pitch : BandPitch N) (h : Hall N v z) : Pitcher h.Seat :=
  fun i s => pitch i (h.pass i s)

lemma face_pos (X : Role U r) (b : Audio f C P v) {pad : ℝ} (hp : 0 < pad) (i t) :
    0 < X.face b pad i t :=
  mul_pos (pow_pos hp _) (cash_pos ..)

lemma quotes_bot (X : Role U r) (b : Audio f C P v) (D : Program) (i p') :
    X.Quotes b D.pad D.H i p' (fun _ _ => ⊥) where
  same _ _ := rfl
  anti _ := antitone_const

  killed _ _ := killed_cut_iff.mpr bot_le
  cost _ _ _ _ := by
    rw [Glass.drop_bot]
    exact mul_nonneg (face_pos _ _ (one_pos.trans D.pad_gt) _ _).le
      (Finset.prod_nonneg fun _ _ => Trips.charge_nonneg ..)

variable [Serre.Available.{u}] {e : Plays X.A k} {pitch : BandPitch N} {T : X.Line b N}

lemma Recording.listen (r : Recording z e a D h.tier pitch T) :
    ∃ M : Mirror X b N z, ∃ δ, Tendsto δ U.f (𝓝 0) ∧
      ∀ᶠ i in U.f, ∀ s, Take M e a D (δ i) i (h.pass i s) (singlePitch pitch h i s) (air T h i s) := by
  obtain ⟨M, δ, err, c⟩ := r
  refine ⟨M, δ, err, ?_⟩
  filter_upwards [c, h.low] with i hi low s
  exact hi _ (low _ _)

lemma Recording.book (r : Recording z e a D h.tier pitch T) :
    ∀ᶠ i in U.f, ∀ s, singlePitch pitch h i s a ∈ D.scale.book := by
  obtain ⟨_, _, _, g⟩ := r.listen
  exact g.mono fun i hi s => (hi s).book

lemma Recording.voted (r : Recording z e a D h.tier pitch T) :
    Voted D (replay T h) (singlePitch pitch h) := by
  obtain ⟨_, _, _, g⟩ := r.listen
  refine g.mono fun i hi s => ?_
  unfold replay
  by_cases p : h.openSeat i s
  · simpa only [ite_eq_left p] using (hi s).quotes
  · simp only [ite_eq_right p]
    exact quotes_bot ..

def Gilt (X : Role U r) (b : Audio f C P v) (H) (q : (X.aerial b).Pic v)
    {L} (tickets : X.Tickets b L) :=
  ∃ u, ((X.aerial b).sound v).Shows u q ∧ (∃ c, (X.aerial b).Rated v H c u) ∧
    ∀ ε > 0, ∀ᶠ i in U.f, ∀ s, gap (tickets i s 0 0) (u i) ≤ ε * (v.width i * X.buck b i)

lemma Recording.gilt (r : Recording z e a D h.tier pitch T) :
    X.Gilt b D.H (X.mark b N 0 z D.H) (replay T h) := by
  obtain ⟨M, δ, err, g⟩ := r.listen
  refine ⟨_, M.shows .., M.rated _ _ D.Hpos.le, fun ε he => ?_⟩
  filter_upwards [g, err.eventually_le_const he] with i gi hi s
  have pos := mul_pos (v.width_pos i) (buck_pos X b i)
  unfold replay
  split
  · next hs =>
    apply le_trans _ (mul_le_mul_of_nonneg_right hi pos.le)
    have g := (gi s).low 0 D.zero 0 D.keys.zero (h.stand.rooted ..) (h.real _ _ hs)
    simpa only [Glass.cheap, Pi.single_zero] using g
  · rw [gap_bot_left]
    exact (mul_pos he pos).le

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
