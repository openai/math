module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceMorning

/-!
# Actual tape authorities

One common costume over all terrains for this script; year pilots expose
the spark behind plan-based cuts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open CategoryTheory.Langlands
open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

structure Tape (P : Plate l E s) (D : Vox R p C) where
  spark (r : s.Record) (e : ℝ) : Spark S D r.tray.badgeZoom
    (P.win.locker e).gear (P.actor.chart r).book

namespace Tape

variable {P : Plate l E s} {D : Vox R p C}

abbrev filmZoom (m : I → s.Record) := fun i => (m i).tray.badgeZoom

abbrev series (x : Tape P D) (m : I → s.Record) (e : I → ℝ) :=
  fun i => x.spark (m i) (e i)

def Tested (U : UFrame I) (P : Plate l E s) (T : I → Terrain l y)
    (m : I → s.Record) (A : Badges) : Prop :=
  ∀ B, B ⊆ A → Agenda.Pass (P.film.patch T).agenda U
    (fun i => B.withZoom (filmZoom m i)) (fun i => (m i).plan _)

structure Auth (x : Tape P D) (H : Fleet R p) : Prop where
  costumer : E.On
  member : H.has D
  ready : P.actor.Ready
  general : P.win.General
  scale {y : ℕ → S.QuakeShape} (t : Terrain l y) :
    (P.ask t).scale = (H.ore S).regulator t.sched
  spark (r : s.Record) {e} : r.Sound → 0 < e →
    (x.spark r e).Good (H.ore S) r.tray.badges
  works {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} [U.CI]
      {f A z} {T : I → Terrain l y} :
    Terrain.Season U f T → Terrain.On U f A z →
    Agenda.Works (P.film.patch T).agenda U A z
  paid {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} [U.CI]
      {f A} {m : I → s.Record} {e : I → ℝ} {T : I → Terrain l y} {t} :
    Terrain.Climate U f T t → Terrain.Fits f t → (∀ᶠ i in U.f, Terrain.Fits f (T i)) →
    Terrain.On U f A (filmZoom m) → A.Nonempty →
    (∀ᶠ i in U.f, (m i).Sound ∧ A ⊆ (m i).tray.badges ∧ 0 < e i) →
    Tested U P T m A →
    Spark.Paid (x.series m e) U T t (H.ore S) A

variable {x : Tape P D} {H : Fleet R p} {f : Face}

lemma Auth.morning (a : x.Auth H) [U.CI]
    {m : I → s.Record} {e : I → ℝ} {T : I → Terrain l y} {t} {A}
    (c : Terrain.Climate U f T t) (ft : Terrain.Fits f t)
    (fits : ∀ᶠ i in U.f, Terrain.Fits f (T i))
    (o : Terrain.On U f A (filmZoom m))
    (s : ∀ᶠ i in U.f, (m i).Sound ∧ A ⊆ (m i).tray.badges)
    (w : ∃ d, 0 < d ∧ ∀ᶠ i in U.f, d ≤ e i)
    (pass : Tested U P T m A) :
    Spark.Morning (x.series m e) U H f T t A := by
  obtain ⟨d,p,w⟩ := w
  refine ⟨c, o, fun _ => a.member, ⟨d,p,w.mono ?_⟩, ?_, ?_⟩
  · intro i wi
    exact wi.trans_eq (a.general.width (p.trans_le wi)).symm
  · exact (s.and w).mono fun _ h =>
      (a.spark _ h.1.1 (p.trans_le h.2)).mono h.1.2
  intro B sub n
  exact a.paid c ft fits (o.sub sub) n
    ((s.and w).mono fun _ h => ⟨h.1.1, sub.trans h.1.2, p.trans_le h.2⟩)
    (fun _ t => pass _ (t.trans sub))

end Tape
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
