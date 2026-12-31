module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG
open scoped Ac


/-! # Enlarging stamps

Criterion for a Studio over larger coefficients, same tester,
vertices covered, enlarging the seed arrows.

This is the seam (syntax, desired law). -/

variable {ι : Type}

abbrev inkFunctor {H K : Heart} (F : AF H.C K.C) : H.C ⥤ K.C where
  obj := F.obj
  map := F.map
  map_id := F.map_aid
  map_comp := F.map_seq

structure Stamp (U : Studio ι) where
  heart : Heart
  ink : AF U.heart.C heart.C
  seed : Graph
  inc : Graph.Map U.seed seed
  roll : Roll seed U.test.Packet heart.C

namespace Stamp

variable {U : Studio ι} (s : Stamp U)

abbrev studio : Studio ι where
  test := U.test
  heart := s.heart
  seed := s.seed
  roll := s.roll

abbrev Matches := (U.roll.post (inkFunctor s.ink)).Match (s.roll.pre s.inc)


structure Good (r : ℝ) : Prop where
  pos : 0 < r
  exact : s.ink.Exact
  mass (x) : len s.heart.C (s.ink x) = r * len U.heart.C x
  cover : Function.Surjective s.inc.obj
  agrees : Nonempty s.Matches
  live {i t} : U.roll.live i t → s.roll.live (s.inc.obj i) t
  natural : s.roll.Natural

variable (L : Lab ι) (m : Seal.Mode)

def send : ((U.stage L).sec m).C ⟶ ((s.studio.stage L).sec m).C :=
  (U.stage L).go m ((s.studio.stage L).sec m).P.price (((s.studio.stage L).gen m).pre s.inc)

abbrev At (r : ℝ) : Prop :=
  (U.stage L).At m ((s.studio.stage L).sec m).P.price
    (((s.studio.stage L).gen m).pre s.inc) r (s.send L m)

end Stamp

class StampLaw : Prop where
  enlarge {ι : Type} {U : Studio ι} {s : Stamp U} {r : ℝ} {L : Lab ι} {b : ℕ} :
    s.Good r → U.Valid L b → s.studio.Valid L b ∧ ∀ m, s.At L m r

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
