module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainFlash
import OAI.NumberTheory.Langlands.Flutter

/-!
# A stationary mission

It is sometimes convenient to employ a single actual pose as its own
mission with the identity junction.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.Filter WireSys Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}]

namespace Terrain

variable (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  (t : Terrain l y)

@[implicit_reducible]
def survey : Mission o.sys o l y where
  I := Unit
  U := ⟨pure ()⟩
  terrain := fun _ => t
  crossing := .strictly (fun _ => .id _)

lemma survey_valid : (survey o t).Valid where
  toRaw := Junction.strictly_raw _ _
  close {X p x y} hx e := by
    change x = fun _ => p at hx
    subst x
    have h : 0 = dist p (y ()) := tendsto_nhds_unique e
      (@tendsto_const_nhds _ _ _ (dist p (y ())) _)
    exact funext fun _ => (dist_eq_zero.mp h.symm).symm

lemma survey_lift {w} (x : o.Cuts S w) :
    (survey o t).lift x = fun _ => x :=
  (survey_valid o t).lift_rel _

variable {I : Type} (T : I → Terrain l y) (U : UFrame I)

abbrev scope : Mission.Run (fun _ : I => o.sys) o l y :=
  fun i => survey o (T i)

lemma scope_works : (scope o T).Works U :=
  .of_forall fun _ => survey_valid _ _


@[implicit_reducible]
def surveyor : U.Reindex ((scope o T).during U) where
  toFun i := ⟨i,()⟩
  tendsto' _ e := e

lemma scope_takes {w : I → Sigils} (x : ∀ i, o.Cuts S (w i)) :
    (scope o T).Takes U x (fun j => x j.1) :=
  .of_forall fun _ => rfl

lemma scope_lifted {w : I → Sigils} (x : ∀ i, o.Cuts S (w i)) :
    (scope o T).lifted x = fun j : (scope o T).Log => x j.1 :=
  funext fun _ => congrFun (survey_lift _ _ _) _

end Terrain

/-- Yearly arithmetic broadcasts on stationary missions. -/
def Outpost.Theater [VelocityKit.{0}] (o : Outpost B) (l : S.Scope o.p) :=
  ∃ D, ∀ {y f} (t : Terrain l y) (c : t.Center f),
    ∃ φ : Broadcast S B o.sys f o.tuner, φ.Screen (t.survey o) (fun _ => c) D

namespace Rates

variable [VelocityKit.{0}] {o : Outpost B}

private lemma screen {L : Lab B.K} (h : o.vocal.Good) (n : Net o.geo L)
    (m : Micro) (D E : ℝ) :
    ∃ k, Encloses o.vox m D E k n := by
  let f i := o.vox.score (n.ray i)
  let g i := sensorCut D E (n.loss i) (f i)
  refine ⟨Finset.univ.sup g, f, fun i => ?_, fun i => Finset.le_sup (f := g) (Finset.mem_univ i), ?_⟩
  · refine (Score.Flutter.refl (f i) ?_).mono (by positivity)
    simpa using! h.length L
  · suffices ∀ s : Finset n.Idx, rk (s.sup g) ≤ ∑ i ∈ s, rk (g i) from this _
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hn ih =>
      rw [Finset.sum_insert hn, Finset.sup_insert]
      linarith [rk_sup_add_rk_inf (g i) (s.sup g), rk_nonneg (g i ⊓ s.sup g)]

end Rates

open Rates
variable [VelocityKit.{0}]
  {serve : Outpost B → Prop} {tuner : Tuner} {N D : ℝ} {o : Outpost B}

/-- Production of the survey broadcast using a common license.
All sensor readings for this survey are internal: their jitter
comparisons can be made with zero error. -/
lemma ArchFlash.Sponsor.theater (s : Sponsor S tuner serve N D)
    (h : serve o) (g : o.vocal.Good) (l : S.Scope o.p) :
    o.Theater l := by
  refine ⟨D, ?_⟩
  intro y f t c
  have e := s.tuner h
  subst tuner
  let v : ArchFlash S B o.sys f := {
    bank := fun b m cap _ _ i n =>
      (screen g (n.net b o.choir _ i c) m cap (b.energy o.choir m _ (some i))).choose
  }
  obtain ⟨φ,hφ⟩ := s.broadcast v
  refine ⟨φ,hφ h ⟨Terrain.survey_valid ..,?_⟩⟩
  intro _ b m cap L _ _ r i n
  exact ⟨_,rfl,.of_forall fun _ _ => (screen g ..).choose_spec⟩

end OAI.NumberTheory.Langlands.LatticeModifications
