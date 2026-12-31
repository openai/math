module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

/-!
# Residual atlas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

def nEntries {n : ℕ} {E : Type} [Fintype E] (P : Profile n E) : ℕ :=
  (∑ j, (P.size j)^2 * Fintype.card (P.Factors j)) + n^2 * Fintype.card E

end OAI.NumberTheory.Langlands.LatticeModifications.Profile

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG

variable {R : Roster} (S : Shape R)

namespace Shape

def nEntries := ∑ i, (S.profile i).nEntries

/-- Correction to get raw dimensions from effective dimensions. -/
def overhead (l : ℕ) : ℤ := (l : ℤ) * S.nEntries - S.dim

lemma overhead_add_dim (l : ℕ) : S.overhead l + S.dim = (l : ℤ) * S.nEntries :=
  sub_add_cancel ..

def atlasAct (l : ℕ∞) : Reframe l (S.zeroInput (S.atlas l)) where
  act _ x h := h.act x
  app_act _ _ _ := rfl
  map_act f _ _ h := (h.map_act ..).trans (Actor.Fits.act_congr _ (S.map_input_zero f))
  act_one _ := Actor.Fits.act_one ..
  act_mul _ _ _ ha hb := ha.act_mul hb _

abbrev gd (l : ℕ∞) := (S.atlasAct l).gd


lemma equivariant_forget {l m} (h : m ≤ l) :
    (S.atlasAct l).Equivariant (S.atlasAct m) (S.forget h) :=
  ⟨h, fun _ => rfl, fun _ x ha => ha.forget_act h x⟩

def forgetMap {l m} (h : m ≤ l) : GD.Map (S.gd l) (S.gd m) (S.forget h) :=
  (S.equivariant_forget h).map

end Shape

variable {S}

namespace Layer

variable (O : Layer S)

lemma equivariant_spBase : O.spAct.Equivariant (S.atlasAct O.level) O.spBase :=
  Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => O.base_lift ..)

def spBaseMap : GD.Map O.spAct.gd (S.gd O.level) O.spBase :=
  O.equivariant_spBase.map

end Layer

namespace Special

variable {O : Layer S} (X : Special O)

def base : X.space ⟶ S.atlas O.level := X.map ≫ O.spBase

lemma equivariant_base : X.act.Equivariant (S.atlasAct O.level) X.base :=
  X.equivariant.trans O.equivariant_spBase

def baseMap : GD.Map X.gd (S.gd O.level) X.base :=
  X.equivariant_base.map

end Special
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
