module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Memo
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceHarp
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Day

/-!
# Plugging in actual tapes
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
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] [VelocityKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {V : Vocalist R p C} {x : Tape P V.vox} {H : Fleet R p}

namespace Tape

structure Stock (x : Tape P V.vox) (H : Fleet R p) : Prop where
  auth : x.Auth H
  memo : x.Memo
  member : H.Member V
  harp (r : s.Record) (e) : ∃ k : Spark.Harp V (x.spark r e),
    0 < e → r.Sound → k.Valid r.tray.badges

abbrev reharp {r e flap} (k : Spark.Harp V (x.spark (patch r flap) e)) :
    Spark.Harp V (x.replay r e flap) :=
  ⟨k.clef, k.tuner, k.pad⟩

lemma Stock.plugged
    (h : x.Stock H)
    {m : I → s.Record} {flap : I → Option Tray} {e : I → ℝ} {mask : Badges}
    (valid : ∀ᶠ i in U.f, (patch (m i) (flap i)).Sound ∧
      mask ⊆ (patch (m i) (flap i)).tray.badges)
    (pos : ∀ᶠ i in U.f, 0 < e i) :
    Spark.Plugged (fun _ => V) (fun i => x.replay (m i) (e i) (flap i)) U mask := by
  choose k j using fun i => h.harp (patch (m i) (flap i)) (e i)
  refine ⟨fun i => reharp (k i), (valid.and pos).mono fun i ⟨⟨s,b⟩,p⟩ => ?_⟩
  have t := (j i p s).mono b
  exact ⟨t.sp, t.factor, t.matches'⟩

end Tape

def Shooting.Wired (a : Shooting x U y) : Prop :=
  ∀ᶠ i in U.f, Spark.Plugged (fun _ => V) a.series (a.year i) (a.mask i)

lemma Tape.Stock.wired {a : Shooting x U y} {f : Face}
    (h : x.Stock H) (j : a.Slated f) :
    a.Wired := by
  refine (j.raced.and j.winter).mono fun i ⟨r,w⟩ => ?_
  obtain ⟨t,f,c⟩ := w.limit
  exact h.plugged (r t ⟨c,f⟩).day.masked (.of_forall fun _ => j.pos.trans_le (j.high _))

end Lander

end OAI.NumberTheory.Langlands.LatticeModifications
