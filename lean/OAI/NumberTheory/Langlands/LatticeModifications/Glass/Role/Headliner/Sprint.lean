module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner.Calibrate
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Placard

/-!
# Left tags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner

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
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

open Chorale

variable {d : Day Z (Ax S)}

variable {o : h.Staff} {T : X.Tickets b h.Seat}

open Theater Singer

def rapidTag (T : X.Tickets b h.Seat) (W : Directory o d) (c : Cast Z) :
    (d.left.piece b X N c).Tags W.roll.L :=
  fun i x => T i (W.seat i x) (d.startTint c) (d.noteTint c)

omit [Serre.Available] in
lemma rapid_sum (T : X.Tickets b h.Seat) (W : Directory o d) (c : Cast Z) (i) :
    W.rapid.batch c T i =
      Finset.univ.sup (fun x => T i (W.seat i x) (d.startTint c) (d.noteTint c)) := by
  have := (W.seats i).sup_attach (fun x => T i x (d.startTint c) (d.noteTint c))
  exact this.symm

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma swell_nonneg (W : Directory o d) (c : Cast Z) (i x) :
    0 ≤ swell (W.scale c) d.Q.G i x :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Pitch.nonneg ..)

lemma rapid (s : Headliner d c o T) (W : Directory o d)
    (lead : h.leads = c)
    {coin} (ok : Par U (X.buck b) coin) :
    (d.left.piece b X N c).Rapid (d.tempo v) (Fintype.card (Ax S))
      d.Q (h.grain d) coin (W.scale c) (rapidTag T W c) where
  cal := s.calibrated d.left W
  valid := by
    filter_upwards [s.fire.vote] with i vote
    intro x
    rw [Day.total_tempo]
    exact (vote (W.seat i x)).killed (d.startTint c) (d.noteTint c)
  reaches := by
    apply s.fire.lift d.left s.site le_rfl (W.lit lead) (W.play lead)
    refine Eventually.of_forall fun i => ?_
    rw [rapid_sum, dunk, push_sum, ← Day.tempo_y]
    rfl
  cap := by
    filter_upwards [s.fire.vote, s.covers ok] with i vote cover
    intro x
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cover (swell_nonneg W c i x))
    rw [W.swell_eq, ← mul_assoc, ← s.face]
    exact (vote (W.seat i x)).price_voice c.embed (d.startTint c) 0
      ((face_pos X b d.ap i _).le) s.dress.casts.mem (fun _ => d.Q.G)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Headliner
