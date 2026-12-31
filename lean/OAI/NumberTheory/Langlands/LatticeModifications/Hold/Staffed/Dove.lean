module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Estate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Eclipse

/-!
From neutrality to isomorphism of station meals.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
variable [Serre.Available.{0}]

lemma Staffed.vacant (s : Staffed x U m Y) {a b}
    (u : (plank U (x.lamp m)).ok (glow (x.lamp m) a)) (v : (plank U (x.lamp m)).ok (glow (x.lamp m) b))
    {f : Tape (x.machine m) a b} (n : f.Neutral (m.station U Y) (x.lamp m)) :
    (mealMap U (x.lamp m) f).IsIso := by
  obtain ⟨_, _, _, a'⟩ := s
  let p := clearPath (fun i => (x.lamp m i).film) (fun i => (a'.lamp i).dark) (fun i => (a'.lamp i).factor)
  let l := (p.joint _ _ u).iso
  let r := (p.joint _ _ v).iso
  have sq := (p.joint_arrow _ _ _ u v (f.map (x.lamp m))).comm
  have i := (Tape.neutral_iff_air ..).mp n

  apply (p.beam_faithful U).of_map_isIso
  refine Mor.IsIso.of_seq_right ?_ l.hom_isIso
  exact sq ▸ (i.seq r.hom_isIso)

lemma Staffed.iso_glide [TowKit] (s : Staffed x U m Y) {a b w i j l}
    (u : Wave x U m Y a w i l) (v : Wave x U m Y b w j l)
    (le : ∀ᶠ t in U.f, i t ≤ j t)
    {f : Tape (x.machine m) a b} (g : f.Glides U) :
    (mealMap U (x.lamp m) f).IsIso := by
  let phase : Libration.Phase (m.station U Y) (m.mark Y) ⟨a, w, i, ()⟩ ⟨b, w, j, ()⟩ :=
    ⟨u.marked, v.marked, ⟨_, u.mass, v.mass⟩, u.white, rfl, le⟩
  exact s.vacant (s.fits u) (s.fits v) (phase.glides s.aboard g).1

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
