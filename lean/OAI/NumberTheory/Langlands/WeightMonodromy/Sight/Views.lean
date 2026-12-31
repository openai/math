module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Frame
public import OAI.NumberTheory.Langlands.Panel.Session
public import OAI.NumberTheory.Langlands.GradingGrades

import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.View.Lane

/-!
# Realization into a panel session

At a width, views from successive stages induce a map on flags.
We normalize lengths to one, so the map is isometric.

If a route of markers is matched by layouts almost everywhere,
cleanliness of the layouts is equivalent to fullness of the patch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open _root_.Filter

variable {I : Type} {U : UFrame I} {Ω : I → Type}
variable {X S : GradeSeq.{0,0} U} {G : I → Type} {H : I → ℝ}

/-- A window realized in a session. -/
structure Views (P : Panel.Session U Ω) (M : ∀ i, Signals (Ω i) (X.sys i))
    (L : LensSeq X S G H) (w : I → PosReal) where
  view (i) : View (P.P i) (M i) (L.lens i) (w i) (P.X i)
  unit (i) : len _ (P.X i) = 1

namespace Views

variable {P : Panel.Session U Ω} {M : ∀ i, Signals (Ω i) (X.sys i)}
variable {L : LensSeq X S G H} {w : I → PosReal} (V : Views P M L w)
variable {B : Batch.{0,0} U}

include V in
theorem pos (i) : 0 < len _ (P.X i) := (V.unit i).symm ▸ zero_lt_one

/-- Show the cuts. -/
def showMap : (S.win w).Map P.cuts :=
  .ofExact (fun i => (V.view i).showCut)
    (.of_forall fun i => (V.view i).showCut.monotone)
    (.of_forall fun i x =>
      ((V.view i).showCut.rk_apply x).trans (by rw [(V.view i).scale, V.unit, one_mul]))
    (.of_forall fun i => map_top (V.view i).showCut.toBoundedLatticeHom)

/-- Show the flags. -/
def showFlag : (S.win w).Flags → P.Flag := V.showMap.flag

theorem isometry : Isometry V.showFlag :=
  V.showMap.isometry (V.showMap.isHom_of_sup (.of_forall fun i =>
    map_sup (V.view i).showCut.toBoundedLatticeHom))

theorem zero : V.showFlag 0 = 0 := V.showMap.flag_zero

/-- Lanes at almost all stages. -/
def Lanes (m : Route G H B) (T : P.Layouts (fun i => B.shares i)) : Prop :=
  ∀ᶠ i in U.f, (V.view i).Lane (m i) (T i)

variable {V} {m : Route G H B} {T : P.Layouts (fun i => B.shares i)}

open scoped Topology

theorem Lanes.clean_iff (h : V.Lanes m T) :
    P.Clean T ↔ L.Full m w := by
  let a i := ((L.lens i).patch (m i)).miss (w i)
  let b i := (B.shares i).total - 1
  let d i := (T i).defect (len _)
  have hb : Tendsto b U.f (𝓝 0) := by simpa using B.tendsto_total.sub_const 1
  have he : ∀ᶠ i in U.f, d i = 2 * a i + b i := h.mono fun i hi => by
    simpa only [V.unit, one_mul] using hi.defect (V.pos i)
  constructor
  · intro (hd : Tendsto d U.f (𝓝 0))
    refine ⟨h.mono (fun i hi => hi.safe (V.pos i)), ?_⟩
    have hq : Tendsto (fun i => (d i - b i) / 2) U.f (𝓝 0) := by
      simpa using (hd.sub hb).div_const 2
    change Tendsto a _ _
    apply hq.congr'
    filter_upwards [he] with i hi
    rw [hi]
    ring
  · intro hf
    have ha : Tendsto a U.f (𝓝 0) := hf.full
    have hq : Tendsto (fun i => 2 * a i + b i) U.f (𝓝 0) := by
      simpa using (ha.const_mul 2).add hb
    exact hq.congr' (he.mono fun _ hi => hi.symm)

end Views

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
