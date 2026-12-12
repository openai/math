module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API
public import OAI.NumberTheory.Transcendence.Eff.Algebraic
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-! # Presenting a number field

-/

@[expose] public section
noncomputable section

open IntermediateField

namespace OAI.NumberTheory.Transcendence.Effective.NFViewProof

open MvPolynomial

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S]

def eqns (p : Polynomial R) : Eqns R (Fin 1) :=
  ⟨[p.eval₂ C (X 0)]⟩

lemma solves (p : Polynomial R) (ρ : R →+* A) (a) :
    (eqns p).Solves ρ a ↔ p.eval₂ ρ (a 0) = 0 := by
  simp only [Eqns.Solves,eqns,List.mem_singleton,forall_eq]
  change eval₂Hom ρ a _ = 0 ↔ _
  rw [Polynomial.hom_eval₂,show (eval₂Hom ρ a).comp C = ρ by ext; simp]
  simp

/-- A power basis gives a presentation. -/
def view (pb : PowerBasis R S) : RingView (algebraMap R S) where
  n := 1
  eqns := eqns (minpoly R pb.gen)
  gen _ := pb.gen
  solves := (solves ..).mpr (minpoly.aeval _ _)
  lift_exists ρ a ha := by
    let := ρ.toAlgebra
    let f := pb.lift (a 0) ((solves ..).mp ha)
    refine ⟨f.toRingHom,RingHom.ext f.commutes, funext fun i => ?_⟩
    fin_cases i; exact pb.lift_gen ..
  ext {B} _ f g h e := by
    apply RingHom.ext
    intro x
    obtain ⟨p,rfl⟩ := pb.exists_eq_aeval' x
    rw [Polynomial.aeval_def,Polynomial.hom_eval₂,Polynomial.hom_eval₂,
      h, show f _ = g pb.gen from congrFun e 0]


lemma eff_view :
    Can (ALL (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [ERep R] [ERep S],
      enumRing R ⟶ₑ ALL pb : PowerBasis R S,
        getE pb.gen ⟶ₑ getE (minpoly R pb.gen) ⟶ₑ getE (view pb)) := by
  eff_intro' R S pb
  eff_rep
  eff_change getE (AP.mk 1 (eqns (minpoly R pb.gen))) ∧ₑ
    getE (fun _ : Fin 1 => pb.gen)
  unfold eqns
  eff

theorem assemblyStep [EnumQbar] : NFViewAPI where
  view := by
    eff_intro K _ _
    eff_obtain z e := can_nf_primitive K
    · eff
    let pb : PowerBasis ℚ K :=
      (adjoin.powerBasis (Algebra.IsIntegral.isIntegral z)).map
        ((equivOfEq e).trans topEquiv)
    eff_use view pb
    · eff_have : getE pb.gen
      · eff_change getE z; eff
      eff_apply eff_view <;> eff
    · trivial

end OAI.NumberTheory.Transcendence.Effective.NFViewProof
