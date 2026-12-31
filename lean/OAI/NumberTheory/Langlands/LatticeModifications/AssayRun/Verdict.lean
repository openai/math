module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Loupe
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
import OAI.NumberTheory.Langlands.LatticeModifications.Tender
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Ordinary tests at a fixed-design trial

In a microscope trial (possibly also reading through lags), at
one outpost and with a given terrain:
a **verdict** on the section cuts for a nonempty positive word.
This bundles the two validity tests with their climate:
calibrated speed plan, terrain and validity hypotheses. Here are
the tests in basic units on the actual stage:
predicted volume test on the rank
and individual gap test on every pose allowed in fixed tiers.
The latter also enables a through-width test in physical assays.
Connections to degree and physical assays are elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Supply
open Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

/-- A verdict at a trial. Terms `t`, `T` play the roles of limit and variable
terrain respectively. `cut i` is the actual cut to be evaluated. Through
lag this means a cut after specialization. -/
structure Verdict (L : Loupe I) (f : Face)
    (T : I → Terrain l y) (t : Terrain l y)
    (A : Badges) (cut : ∀ i, o.Cuts S (L.letters A i)) : Prop where
  calibrated : L.Calibrated f
  climate : Terrain.Climate L.frame f T t
  fits : Terrain.Fits f t
  sub : A ⊆ L.pool
  nonempty : A.Nonempty
  rank_limit :
    Tendsto (fun i => rk (cut i) / (T i).unit B.gears (L.letters A i))
      L.f (𝓝 (t.sched.harvest A))
  prize : Terrain.Prize o T t L.frame L.zoom A cut

namespace Verdict

variable {L : Loupe I} {f : Face} {T : I → Terrain l y} {t : Terrain l y} {A : Badges}
variable {cut : ∀ i, o.Cuts S (L.letters A i)}
variable (h : Verdict L f T t A cut)

include h

lemma valid : (Terrain.land T t L.zoom).Valid L.frame A :=
  h.climate.valid (h.calibrated.on h.sub)


/-- RR test at each measured schedule. -/
lemma rr :
    Tendsto (fun i =>
      rk (cut i) / (T i).unit B.gears (L.letters A i) - (T i).sched.harvest A)
      L.f (𝓝 0) := by
  have w : Tendsto (fun i => (T i).sched.harvest A) L.f (𝓝 (t.sched.harvest A)) :=
    h.valid.s.harvest
  simpa only [sub_self] using h.rank_limit.sub w

/-- Individual test. -/
lemma individual (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L.f, ∀ P : (T i).poses (L.letters A i).forget, (T i).Allows (L.letters A i) n P →
      gap (o.vox.rect (T i) (L.letters A i) P) (cut i) ≤ ε * (L.letters A i).mass :=
  (((Terrain.prize_iff o _).mp h.prize).hits n ε hε).mono fun _ hi P hP =>
    hi _ ⟨P, hP, rfl⟩

end Verdict

lemma ofPrize (w : o.Income l)
    {L : Loupe I} {f : Face} {T : I → Terrain l y} {t : Terrain l y} {A : Badges}
    {cut : ∀ i, o.Cuts S (L.letters A i)}
    (cal : L.Calibrated f)
    (cl : Terrain.Climate L.frame f T t) (fit : Terrain.Fits f t)
    (sub : A ⊆ L.pool) (single : A.slots.card = 1)
    (win : Terrain.Prize o T t L.frame L.zoom A cut) :
    Verdict L f T t A cut := by
  have ne : A.Nonempty := by
    have : A.slots.Nonempty := Finset.card_pos.mp (by rw [single]; exact Nat.zero_lt_succ _)
    exact Finset.image_nonempty.mp this
  have paid := (w cl fit (cal.on sub) ne).paid single
  exact ⟨cal, cl, fit, sub, ne, ((Terrain.prize_iff o _).mp win).tendsto
    ((Terrain.paid_iff o).mp paid).2 (.of_forall fun _ => Terrain.unit_pos ..), win⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
