module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure

/-!
# Passive samples
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


variable [Serre.Available.{0}] {Z : Type}

lemma Starlight.develops {X : f.A U} {k : Sb (f.see U X)}
    (h : ∃ p, (f.see U).sub p = k) :
    (f.see U).sub (f.develop U k) = k :=
  Classical.epsilon_spec h

lemma Starlight.scales_see (f : Starlight) (U : UFrame I) : (f.see U).Scales 1 :=
  Stock.Step.functor_scales _ _ _

abbrev Slate.print (s : Slate f U m) (r : Recipe U (f.lamp m) Z) (w : Qty) (z : Z) :=
  s.clip (r.k w _ z)

abbrev Slate.frame (s t : Slate f U m) (r : Recipe U (f.lamp m) Z) (w : Qty) (z : Z) :=
  s.crop t (r.k w _ z)

def Soak (F : Face) (r : Recipe U (f.lamp m) Z) (wide : Qty → Prop) :=
  ∀ {w} (s : Slate f U m) {y Mk c}, wide w →
    Swell (f.press m) (m.station U F) w s.box y Mk c →
      ∀ z, (f.see U).sub (s.print r w z) = s.solo.hom.pull (r.k w _ z)

namespace Soak

variable {F : Face} {r : Recipe U (f.lamp m) Z} {wide thin : Qty → Prop}
  (h : Soak F r wide) {s t : Slate f U m} {w : Qty}

include h

lemma mono (w : ∀ q, thin q → wide q) : Soak F r thin :=
  fun s _ _ _ a => h s (w _ a)

lemma crop {y mk c} (ps : s.Poses t) (q : wide w)
    (a : Swell (f.press m) (m.station U F) w (s.box.mul t.box) y mk c)
    (z : Z) :
    (f.see U).sub (s.frame t r w z) = (s.fuse t).pull (r.k w _ z) := by
  refine Starlight.develops ⟨ps.band.pull (ps.slate.print r w z), ?_⟩
  rw [(f.scales_see U).exact.sub_pull, h ps.slate q a,ps.fuse,Mor.seq_pull]

lemma kernel {S T : Photo f U m} {y mk c} (ps : S.toSlate.Poses T.toSlate)
    (q : wide (S.w+T.w))
    (a : Swell (f.press m) (m.station U F) (S.w+T.w) (S.box.mul T.box) y mk c)
    (z : Z) :
    (f.see U).sub (S.kernel T r z) = (S.twice T).pull (r.k (S.w+T.w) _ z) := by
  rw [Photo.kernel,(f.scales_see U).exact.sub_pull, h.crop ps q a z,
    Photo.twice,Mor.seq_pull]

end Soak

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
