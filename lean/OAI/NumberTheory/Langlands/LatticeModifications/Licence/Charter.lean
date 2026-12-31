module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.Probe.Repaint

/-! # Tester tariff is determined by line evaluation rules -/

@[expose] public section

noncomputable section


-- Control defeq costs on tester representations
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG Probe

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {S : Test ι} {M : Metal}
variable {b : ℕ} [CanvasLaw]

theorem tariff (s : S.Rich b) (a : Axis d S) (cone : S.cone = Lab.orthant ι)
    (k : M.Good) {h} :
    ∃ Q, Charter d S M Q ∧ Set.EqOn Q (S.venue M.price h).P.price upper := by
  classical
  obtain ⟨u,f,w,⟨p⟩⟩ := a
  let r := s.priced k.complete
  let m : {P : Price M.C.triCat // P.Complete} := ⟨_, k.complete⟩
  let W : (ι → ℂ) → Price (S.Rep M.C).triCat := (S.venue M.price h).P.price
  let z0 : ι → ℂ := fun _ => Complex.I
  have hz0 : z0 ∈ upper := fun _ => by simp [z0]
  let Q := fun z => W (if z ∈ upper then z else z0)
  have eq : Set.EqOn Q W upper := fun z hz => congrArg W (ite_eq_left hz)
  have c (z) : (Q z).Complete := by
    refine r.complete ?_
    rw [cone]
    split
    · assumption
    · exact hz0


  let l := fun x => p.f.obj (bundle d x)
  have ll : Lines S l := fun x => ⟨p.rank x, (p.label x).trans (f x)⟩
  have model {l'} (k : Lines S l') : Model d (evalLines S M l') M.price Q := by
    refine (Probe.model d m).tuned (p.arm.pre M.C).obj ?_ ?_ ?_ c
    · intro z hz X
      have v := p.display (h := h) s m hz (by rw [w, cone]; exact hz)
      rw [w] at v
      rw [eq hz]
      exact .display v X
    · intro x X
      apply Tuned.of_iso
      change Nonempty (X.h.obj (S.gen.obj (l' x)) ≅ X.h.obj (p.arm.ob _))
      rw [p.arm_ob]
      exact (s.toRanked.iso ((k x).2.trans (ll x).2.symm) ((k x).1.trans (ll x).1.symm)).map
        X.h.mapIso
    · exact fun x => (S.atPacket M.C _).exact
  refine ⟨Q, ⟨cone, k, s.toGood, ⟨u,f,w,⟨p⟩⟩, ⟨_,ll⟩, model, ?_⟩, eq⟩
  intro l V k v z hz
  exact (v.eq (model k) hz).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
