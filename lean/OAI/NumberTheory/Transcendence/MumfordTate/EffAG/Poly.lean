module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import OAI.NumberTheory.Transcendence.Eff.Quot

/-! # Effective polynomial presentations

This is algebra, not relying on the effective scheme API.
Basics of `Eqns` and `AP`. We prove the algorithms without needing
noetherianity (or even finite number of variables), giving `EqnsAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-! ## Some binder macros -/

namespace Symbolic

scoped macro "RR " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) [CommRing $R] [ERep $R], $t)

scoped macro "ER " R:ident ", " t:term : term =>
  `(RR $R, enumRing $R ⟶ₑ $t)

scoped macro "IDX " i:ident ", " t:term : term =>
  `(ALL ($i:ident : Type) [ERep $i], $t)

scoped macro "FIN " i:ident ", " t:term : term =>
  `(IDX $i, finData $i ⟶ₑ $t)

end Symbolic

open Symbolic

namespace EqnsEff

@[effect] lemma enum :
    Can (RR R, IDX ι, enumerate R ⟶ₑ enumerate ι ⟶ₑ enumerate (Eqns R ι)) := by
  eff_intro' R ι
  eff_enum Eqns.mk
  · exact fun x => ⟨_, rfl⟩
  · eff
  · eff

@[effect] lemma eqnsEq :
    Can (ER R, IDX ι, semiEqE ι ⟶ₑ semiEqE (Eqns R ι)) := by
  eff_intro' R ι E F
  eff_semi_via E.rels = F.rels
  · eff
  · cases E; cases F; simp

@[effect] lemma ideal :
    Can (RR R, IDX ι, INPUT E : Eqns R ι, getE E.ideal) := by
  unfold Eqns.ideal; eff

@[effect] lemma quot :
    Can (RR R, IDX ι, ALL E : Eqns R ι, getE E.quot) := by
  unfold Eqns.quot; eff

@[effect] lemma base :
    Can (RR R, IDX ι, ALL E : Eqns R ι, getE E.base) := by
  unfold Eqns.base; eff

@[effect] lemma gen :
    Can (RR R, IDX ι, getE (1 : R) ⟶ₑ ALL E : Eqns R ι, getE E.gen) := by
  unfold Eqns.gen; eff

@[effect] lemma solves :
    Can (RR R, ER A, IDX ι,
      INPUT (E : Eqns R ι) (ρ : R →+* A) (a : ι → A), semi (E.Solves ρ a)) := by
  unfold Eqns.Solves; eff

@[effect] lemma lift :
    Can (RR R, RR A, IDX ι, ringOps A ⟶ₑ
      ALL E : Eqns R ι, INPUT (ρ : R →+* A) (a : ι → A),
        ALL h, getE (E.lift ρ a h)) := by
  eff_intro' R A ι +_ E ρ a h x
  eff_destruct! x with [b]
  eff_change getE (MvPolynomial.eval₂Hom ρ a b)
  eff

@[effect] lemma apEnum :
    Can (RR R, enumerate R ⟶ₑ enumerate (AP R)) := by
  eff_intro' R
  eff_enum fun x : (Σ n, Eqns R (Fin n)) => AP.mk x.1 x.2
  · exact fun x => ⟨⟨x.n,x.eqns⟩,rfl⟩
  · eff
  · eff

@[effect] lemma apEq :
    Can (ER R, semiEqE (AP R)) := by
  eff_intro' R P Q
  let inj : AP R → Σ n, Eqns R (Fin n) := fun P => ⟨P.n,P.eqns⟩
  eff_semi_via inj P = inj Q
  · unfold inj; eff
  · exact ⟨fun h => congrArg (fun x => AP.mk x.1 x.2) h, congrArg inj⟩

end EqnsEff

lemma EqnsAPI.assemblyStep : EqnsAPI where
  eqns := by eff
  ring := by eff
  solves := by eff
  ap := by eff

end OAI.NumberTheory.Transcendence.Effective
