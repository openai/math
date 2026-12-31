module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.WireSys.Pull
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Changing wires in an amplifier

* `spectate`: add a spectator wire E. Interchange with the closed spectator
  via the swap isomorphism.
* `pull` along tensor functor and compatible battery pack transport.

Using the hypothesis `Reamp`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open scoped Ac
universe u

variable {N M : Ac.{u}} [Tensor N] [Tensor M]
variable {S T : Store.{u}} {B : ChartBook S} {C : ChartBook T}
variable {K : PackOn B N} {L : PackOn C M}
variable {ρ : S.Hom T} {p : B.Morphism C ρ}

/-- Battery conversion isomorphism. -/
def adapter {F : TFun N M} (c : K.Transport L p F) (i : B.Chart) (X : N) :
    IsoA (L.bat (p i) ⊗ₒ F X) (F (K.bat i ⊗ₒ X)) :=
  ((tRight _).iso (c.bat i)).trans (F.mul ..)

/-- Interchanging wires on the left. -/
def turn (E A X : N) : IsoA (E ⊗ₒ A ⊗ₒ X) (A ⊗ₒ E ⊗ₒ X) :=
  (tAssoc ..).symm.trans (((tRight _).iso (tBraid E A)).trans (tAssoc ..))

section

variable {P Q : WireSys M} {F : TFun N M}

structure IsPull (A : P.Amplifier L Q) (c : K.Transport L p F)
    (D : (P.pull F).Amplifier K (Q.pull F)) : Prop where
  base {X} (u : P.pred (F X)) : D.base u = A.base u
  close (i) {X} (u : P.pred (F (K.bat i ⊗ₒ X))) :
    D.close i u = A.close (p i) (P.map (adapter c i X).inv u)
  dances {V : Store.{u}} {σ : T.Hom V} {s : ∀ Y, Storage V (Q.pred Y)} :
    A.Dances σ s → D.Dances (ρ.seq σ) (fun X => s (F X))

end

variable {P Q : WireSys N} {E : N}

theorem mass (A : P.Amplifier K Q) (h : P.mass E = 1) : Q.mass E = 1 :=
  (A.base.mass_eq E).symm.trans h

structure IsSpectate (A : P.Amplifier K Q) (h : P.mass E = 1)
    (D : (P.spectate E h).Amplifier K (Q.spectate E (A.mass h))) : Prop where
  base {X} (u : P.pred (E ⊗ₒ X)) : D.base u = A.base u
  close (i) {X} (u : P.pred (E ⊗ₒ K.bat i ⊗ₒ X)) :
    D.close i u = A.close i (P.map (turn ..).hom u)
  lift (i) {X} (u : P.pred (K.bat i ⊗ₒ X)) :
    D.close i (P.spectateEmb E h u) = Q.spectateEmb E (A.mass h) (A.close i u)
  dances {V : Store.{u}} {σ : S.Hom V} {s : ∀ Y, Storage V (Q.pred Y)} :
    A.Dances σ s → D.Dances σ (fun X => s (E ⊗ₒ X))

end OAI.NumberTheory.Langlands.WireSys.Amplifier

namespace OAI.NumberTheory.Langlands
universe u

/-- Amplifier reindexing kit. -/
class Reamp : Prop where
  pull {N M : Ac.{u}} [Tensor N] [Tensor M] {S T : Store.{u}}
      {B : ChartBook S} {C : ChartBook T} {K : PackOn B N} {L : PackOn C M}
      {ρ : S.Hom T} {p : B.Morphism C ρ} {F : TFun N M} {P Q : WireSys M}
      (A : P.Amplifier L Q) (c : K.Transport L p F) :
    ∃ D, A.IsPull c D
  spectate {N : Ac.{u}} [Tensor N] {S : Store.{u}}
      {B : ChartBook S} {K : PackOn B N} {E : N} {P Q : WireSys N}
      (A : P.Amplifier K Q) (h : P.mass E = 1) :
    ∃ D, A.IsSpectate h D

namespace WireSys.Amplifier
open scoped Ac

variable [Reamp.{u}] {N M : Ac.{u}} [Tensor N] [Tensor M]
variable {S T : Store.{u}} {B : ChartBook S} {C : ChartBook T}
variable {K : PackOn B N} {L : PackOn C M}
variable {ρ : S.Hom T} {p : B.Morphism C ρ}

section

variable {P Q : WireSys M} {F : TFun N M}
  (A : P.Amplifier L Q) (c : K.Transport L p F)

/-- Pull back an amplifier across wires and a map of packs. -/
def pull : (P.pull F).Amplifier K (Q.pull F) :=
  (Reamp.pull A c).choose

theorem pull_spec : A.IsPull c (A.pull c) :=
  (Reamp.pull A c).choose_spec

end

variable {P Q : WireSys N} {E : N}
  (A : P.Amplifier K Q) (h : P.mass E = 1)

/-- Add a spectator to an amplifier. -/
def spectate : (P.spectate E h).Amplifier K (Q.spectate E (A.mass h)) :=
  (Reamp.spectate A h).choose

theorem spectate_spec : A.IsSpectate h (A.spectate h) :=
  (Reamp.spectate A h).choose_spec

theorem spectate_full (ha : A.Full) : (A.spectate h).Full := by
  intro X u
  obtain ⟨i,v,e⟩ := ha (X := E ⊗ₒ X) u
  refine ⟨i, P.map (turn E _ _).inv v, ?_⟩
  rw [(A.spectate_spec h).close, P.toPP.map_hom_inv]
  exact e

end WireSys.Amplifier
end OAI.NumberTheory.Langlands
