module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reed.Ledger.ScopeLight

/-!
# Emission for one active letter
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

variable [Serre.Available.{u}]
  {X : Role U r} {b : Audio f C P v} {D : Program} {n : ℕ}

open Crystal.Singer

lemma Reed.emit (L : Reed X b a N D n) {δ : ℝ} (hd : 0 < δ) :
    Nonempty (Emit X b L.play a N D n δ (L.stone 0)) := by
  obtain ⟨M⟩ := L.ledger hd
  obtain ⟨z, hz⟩ := choiceOn M.tune
  have buffer : On N U n fun i m => z i m ∈ Set.Icc 0
      (v.width i * D.P - v.width i * D.E) := by
    filter_upwards [hz] with i hi m hm
    refine ⟨(hi m hm).1.1, (hi m hm).1.2.trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left D.Buffer (v.width_pos i).le]
  have : Nonempty Pitch := ⟨⟨fun _ => 0, antitone_const, fun _ => le_rfl, fun _ => zero_le_one⟩⟩
  have tune : On N U n fun i m => ∃ p ∈ D.scale.book,
      ∀ t ∈ D.launches, Plucked (fun g => M.fiber z t (D.keys.press g) i m)
        (D.pad * X.cash b (cheap a t) i) p :=
    hz.mono fun i hi m hm => (hi m hm).2
  obtain ⟨p, tune⟩ := choiceOn tune
  refine ⟨{
    tag := fun t g => M.fiber z t (D.keys.press g)
    pitch := p
    plucked := tune.mono fun i hi m hm => ⟨(hi m hm).1, fun t ht =>
      ⟨(hi m hm).2 t ht, fun _ => crop_killed ..⟩⟩
    low := fun _ _ _ => M.low z _ _
    high := ?_
    lamp := ?_
    still := ?_
  }⟩
  · intro t _ g hg
    rw [show D.keys.press g = ⟨g, hg⟩ from D.keys.press_exact ⟨_, hg⟩]
    exact M.high z t ⟨_, hg⟩
  · intro t ht g hg gp
    rw [show D.keys.press g = ⟨g, hg⟩ from D.keys.press_exact ⟨_, hg⟩]
    exact M.lamps z buffer ht ⟨_, hg⟩ gp
  · refine ⟨fun h hh => (L.gem 0).rate _ h hh _, ?_, ?_, M.nearFiber z _ _⟩
    · refine ⟨D.pad, D.pad_gt.le, ?_⟩
      filter_upwards [tune] with i hi m hm
      refine ⟨crop_killed .., ((hi m hm).2 0 D.zero |>.cap 0).trans ?_⟩
      rw [show cheap a 0 = 0 from Pi.single_zero _]
      exact mul_le_of_le_one_right (mul_nonneg (one_pos.trans D.pad_gt).le
        (cash_pos ..).le) (Pitch.le_one ..)
    · rw [Keys.press_zero]
      exact M.core z buffer _

lemma emitter [U.CI] (pier : Pier.{u} f l)
    (active : X.active) (atom : X.A = {a}) (race : Tempo r U N X.A a)
    (e : Plays X.A k) (D : Program) (n) :
    ∃ d : Amber X b 0, ∀ δ : ℝ, 0 < δ →
      Nonempty (Emit X b e a N D n δ (d.wax e N)) := by
  let stone (t : ℝ) := (amber (b := b) pier.gems active (cheap a t)).some
  let L : Reed X b a N D n := {
    play := e
    atom := atom
    hues := X.hues b pier active
    race := race
    gem := stone
    wraps := fun t _ hg gp => (stone t).soft e pier.ends pier.ok active race gp rfl
      (D.pay_pos.trans_le (D.near hg gp)) D.Ppos (D.late hg gp) _
    ok := pier.ok
  }
  have claim : ∃ d : Amber X b (cheap a 0), ∀ δ : ℝ, 0 < δ →
      Nonempty (Emit X b e a N D n δ (d.wax e N)) :=
    ⟨stone 0, fun _ => L.emit⟩
  rwa [show cheap a 0 = 0 from Pi.single_zero _] at claim

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
