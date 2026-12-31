module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Congruence
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster

/-!
# Detection on leased families
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Roster

open Topology.Langlands

variable (R : Roster)

abbrev keystone (t : ℕ) : Subgroup R.JAll :=
  Subgroup.pi Set.univ (fun _ => J.congruence R.p R.k R.n R.σ t)

lemma mem_keystone {j : R.JAll} (t : ℕ) :
    j ∈ R.keystone t ↔ ∀ i, j i ∈ J.congruence R.p R.k R.n R.σ t :=
  ⟨fun h i => h i trivial,fun h i _ => h i⟩

lemma isCO_keystone [R.Valid] (t : ℕ) : IsCO (R.keystone t) := by

  have h := J.isCO_congruence R.p R.k R.n R.σ t
  exact ⟨isCompact_univ_pi (fun _ => h.isCompact),
    isOpen_set_pi (Set.toFinite _) (fun _ _ => h.isOpen)⟩

end Roster

namespace Shape
variable {R : Roster} (S : Shape R)

class EchoLaw : Prop where
  echo {a t : ℕ} {m : ℕ∞} (r : S.PortRange a t m)
    {A : R.Alg} [PerfectRing A R.p] [Nontrivial A]
    (b : Badge S A) (hb : ∃ x, (S.coreIncl a).app x = b.pole) (j : R.JAll) :
    b.slip t m = (j • b).slip t m ↔ j ∈ R.keystone t

variable {t : ℕ} {m l : ℕ∞} {Y : Space R.k} {f : Y ⟶ S.poles}
    (h : S.Fits m l) (s : S.Safe t m f)

lemma cover_lease [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]
    (s : S.Safe t m f) {A : R.Alg} [PerfectRing A R.p]
    (x : S.atlas ⊤ A) (d : S.lease t h f A) (e : (S.forget le_top).app x = d.1.2) :
    WithCover (fun _ _ φ =>
      ∃ b : Badge S _, b.Seals ((S.lease ..).map φ d) ∧ b.data = (S.atlas ⊤).map φ x) :=
  cover_badge _ s.range s.choose_spec.2 _ _ e

variable [S.EchoLaw]

include s in
lemma exchange {A : R.Alg} [PerfectRing A R.p] [Nontrivial A]
    (b : Badge S A) (d : S.lease t h f A) (hb : b.Seals d) (j : R.JAll) :
    (j • b).Seals d ↔ j ∈ R.keystone t := by
  have c : ∃ x, (S.coreIncl s.choose).app x = b.pole := by
    rw [hb.pole]
    refine ⟨s.choose_spec.2.lift.app ((S.target ..).app d), ?_⟩
    rw [← comp_app,WithinCores.lift_incl]
  rw [← EchoLaw.echo s.range b c]
  exact ⟨fun hd => hb.slip.trans hd.slip.symm, fun e => ⟨hb.low,e.symm.trans hb.slip⟩⟩

def fogLamp [Mono f] [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E] :
    Detect (S.deliver h s) (R.keystone t) where
  rel b d := b.Seals d
  over _ _ hd := hd.low
  act _ _ hd := hd.act s
  map φ _ _ hd := hd.map φ
  lift := S.cover_lease h s
  change hA b d d' j hd hd' := by
    have := hA.nontrivial
    rw [← S.exchange h s b d hd j]
    exact ⟨fun e => e.symm ▸ hd',fun k =>
      k.ext hd' (app_injective f (k.pole.symm.trans hd'.pole))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
