module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bright.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.Probe.Repaint

/-! # Tell prices along rulers -/

@[expose] public section

noncomputable section


-- Control defeq costs on tester representations
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bright

open DG Probe Lab

variable {ι : Type} {S : Test ι} {M : Metal} {b : ℕ} [CanvasLaw]

theorem compass_of_coverage (s : S.Rich b) (k : M.Good) (c : Coverage S) :
    Compass S M b := by
  classical
  have r := s.priced k.complete
  refine ⟨s,k,r,c,?_⟩
  intro σ _ u d hp
  obtain ⟨p⟩ := hp.pencil
  let l₀ := fun x => p.f.obj (bundle d x)
  have ll : Lines S u l₀ := fun x => ⟨p.rank x,p.label x⟩

  let m : {P : Price M.C.triCat // P.Complete} := ⟨_, k.complete⟩
  let W : _ → Price (S.Rep M.C).triCat := (S.venue M.price r.feasible).P.price
  let wz z := u.route (if z ∈ upper then z else (fun _ => Complex.I))
  let Q := fun z => W (wz z)
  have eq : ∀ z ∈ upper, W (u.route z) = Q z := fun z hz => by simp [Q,wz,hz]
  have cp (z) : (Q z).Complete := by
    refine r.complete (hp.valid ?_)
    split
    · assumption
    · exact fun _ => by simp

  have model {l} (hl : Lines S u l) : Model d (evaluation S M l) M.price Q := by
    refine (Probe.model d m).tuned (p.arm.pre M.C).obj ?_ ?_ ?_ cp
    · intro z hz X
      rw [← eq _ hz]
      exact .display (p.display s m hz (hp.valid hz)) X
    · intro x X
      apply Tuned.of_iso
      change Nonempty (X.h.obj (S.gen.obj (l x)) ≅ X.h.obj (p.arm.ob _))
      rw [p.arm_ob]
      exact (s.toRanked.iso ((hl x).2.trans (ll x).2.symm)
        ((hl x).1.trans (ll x).1.symm)).map X.h.mapIso
    · exact fun x => (S.atPacket M.C _).exact

  refine ⟨⟨_,ll⟩,fun h => ⟨Q,model h,eq⟩,?_⟩
  intro l V h v z hz
  have e := Probe.View.eq (Γ := evaluation S M l) (C := S.Rep M.C) (A := M.C.triCat)
    v (model h) hz
  exact (eq _ hz).trans e.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Bright
