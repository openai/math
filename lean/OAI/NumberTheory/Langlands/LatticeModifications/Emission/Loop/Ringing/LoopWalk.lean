module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.LoopTrack
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Paste
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Expansion

/-!
Acceleration along full-visible walks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission _root_.CategoryTheory Filter

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}
variable {I : Type} {U : UFrame I}
variable {D : Depot K}
variable {y : Year K S} {p : y.Buttons} {s : ℕ → ℕ} {A : S.Request} {c F : Face}
variable {i j : (S.theme I).Pad U}

namespace Emission.Loop.Ringing
open Lab

variable [Theme.GrowLaw] (h : Ringing U y p s A c F) (l : D.Law)
include h l

lemma passport (hi : Fits A c F i) :
    (D.hub (years y I) c i).Passport
      (Catalog.family U (fun _ => D.hub (years y I) c i)).book
      (.id _) 1 (D.accel y A c F i) :=
  (l.replay.passport (h.again hi)).comp_flat <|
    (h.twice.passport l.toBasicLaw (h.slow_fits hi) (h.fast_fits hi) (cross hi hi)).comp_flat
      (l.scanRules.passport (h.festival.choir (h.fast_fits hi) (waves hi)))

lemma expand (hi : Fits A c F i)
    {A' : S.Request} {F' : Face} (h' : Ringing U y p s A' c F') (e : F ⊆ F')
    (o : (patch A _).Opens (patch A' _) (U := two U) ⊤ F) :
    D.accel y A c F i = D.accel y A' c F' i := by
  unfold Depot.accel
  rw [Years.Stretch.walk ⟨h.twice, h'.twice, e, o⟩ l.toBasicLaw
    (h.slow_fits hi) (h.fast_fits hi) (cross hi hi)]

variable [Price.InitialAPI] [BookLaw]

lemma walk (hi : Fits A c F i) (hj : Fits A c F j) (t : i.tempo ≤ j.tempo) :
    Slab U (fun _ => D.hub (years y I) c i) (fun _ => D.hub (years y I) c j)
      (D.walk (years y I) (patch A I) c F i j)
      (D.accel y A c F i) (D.accel y A c F j)
      (fun _ => D.walk (years y I) (patch A I) c F i j) := by
  have s : (left i).tempo ≤ (left j).tempo := Tempo.play_mono _ t
  have f : (right i).tempo ≤ (right j).tempo := Tempo.play_mono _ t
  have tr := h.twice.tracks l.toBasicLaw
  have ti := h.slow_fits hi
  have tj := h.slow_fits hj
  have ui := h.fast_fits hi
  have uj := h.fast_fits hj
  exact ((h.festival.walk l ui (waves hi) uj (waves hj) f (.of_forall fun _ => t)).pre
    ⟨(tr.comp ti tj uj s (cross hj hj)).trans (tr.comp ti ui uj (cross hi hi) f).symm⟩).pre
      ((h.reunion (slow U)).walk l hi (hi.valid.sync_left _) ti.in_time hj
        (hj.valid.sync_left _) tj.in_time t s)

end Emission.Loop.Ringing

end OAI.NumberTheory.Langlands.LatticeModifications
