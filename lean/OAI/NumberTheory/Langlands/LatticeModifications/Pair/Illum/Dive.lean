module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GallerySwim
public import OAI.NumberTheory.Langlands.Stock.Inert
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EchoDuel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankOps
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
# Badge via Punch and Pearl access
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide Hold Stereo

variable {F : Face} {u : Qty}

lemma Slate.Clicks.floats {a : Slate f U m} (x : a.Clicks F u) : a.Floats F u :=
  x.choose_spec.swarm (show (0:ℚ) ≤ 0 from le_rfl)

variable [Serre.Available.{0}]

omit [Serre.Available] in
lemma Pearl.clicks (x : Pearl f U m F) : x.slate.Clicks F x.fare :=
  ⟨x.year,x.wave⟩

/-- Rotation-capable path to a Pearl. -/
def Diving (f : Starlight) (U : UFrame I) (m : f.records I) (F : Face) (firm : Prop) :=
  ∀ {a : Slate f U m} {u}, a.Clicks F u →
    ∃ (x : Pearl f U m F) (α : x.slate.Change a),
      x.fare = u ∧ Slate.Skates F firm u x.slate a α

variable {p : (f.years I).Buttons} {d : ℕ → ℕ} {t : Twin}
  (re : Ready U p d t m)
  {Z : Type} {r : Recipe U (f.lamp m) Z} {wide : Qty → Prop} {firm : Prop}

omit [Serre.Available] in
lemma joint_click (re : Ready U p d t m) {a b : Slate f U m} {y z v}
    (x : Wave _ U m t.fx a.box u y 1) (w : Wave _ U m t.fy b.box v z 1) :
    Wave _ U m t.face (a.box.mul b.box) (u+v) (y+z) 1 := by
  simpa only [one_mul] using! re.estate.merge false x w

include re in
theorem dive (e : Echo U f.W) (hi : f.W.Inert)
    (so : Soak t.face r wide)
    (pu : Punch t U m r wide)
    (po : Tidepool t r wide firm)
    (l : Diving f U m t.fx firm) (k : Diving f U m t.fy firm) :
    Badge t r wide := by
  intro u v a b w xa yb z
  obtain ⟨x,α,rfl,s⟩ := l xa
  obtain ⟨y,β,rfl,j⟩ := k yb
  obtain ⟨_,xa⟩ := xa
  obtain ⟨_,yb⟩ := yb
  have src := joint_click re (a:=x.slate) (b:=y.slate) x.wave y.wave
  have tgt := joint_click re (a:=a) (b:=b) xa yb
  have p := so.crop (Slate.splits re s.start j.start).poses w src z
  have q := so.crop (Slate.splits re s.stop j.stop).poses w tgt z
  have sw := Slate.skateSwivel e re po w s j ⟨_,_,_,src⟩ ⟨_,_,_,tgt⟩ z
  unfold Slate.pairInk at sw
  rw [← p, ← q] at sw
  exact sw.credit (echoLatch e hi) (echoDuel e) (pu x y w src z _ p)

lemma Badge.kernel (h : Badge t r wide) (a b : Photo f U m) (w : wide (a.w+b.w))
    (x : a.toSlate.Clicks t.fx a.w) (y : b.toSlate.Clicks t.fy b.w) (z : Z) :
    stepBank U _ (a.kernel b r z) 0 :=
  stepBank.pull (h w x y z) a.ι b.ι

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
