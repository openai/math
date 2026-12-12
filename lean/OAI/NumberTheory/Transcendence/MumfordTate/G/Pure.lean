module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.InputDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.MumfordTate.G.CrPure
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization

/-!
# Descending to a pure system over ℚ
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open MumfordTate Groups

variable {K L : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n} {geo : GeoPred} {w : ℤ} {t : Sys ⊥ Unit}

namespace Groups.RSys

lemma pureWeight_base (hk : K ≤ L) :
    (X.base hk).PureWeight RI.hod w ↔ X.PureWeight RI.hod w := .rfl

lemma GoodWeights.base (hx : X.GoodWeights RI.hod) (hk : K ≤ L) :
    (X.base hk).GoodWeights RI.hod :=
  hx.restrict hk rfl

end Groups.RSys


namespace MumfordTate
namespace GeoClosed

variable (hc : GeoClosed geo)
variable (hg : AllRat geo (fun _ _ _ X => X.GoodWeights RI.hod))
include hc hg

lemma allSys_goodWeights :
    AllSys geo (fun _ _ _ _ _ X => X.GoodWeights RI.hod) := by
  intro K _ _ _ _ X hx
  obtain ⟨_, Y, hy, hs⟩ := hc.descend hx
  exact ((hg Y hy).base bot_le).subquotient hs

lemma descend_pure [NumberField K] (hx : geo K X) (hw : X.PureWeight RI.hod w) :
    ∃ (m : FI) (Y : Sys ⊥ m), geo ⊥ Y ∧ Y.PureWeight RI.hod w ∧ X.Subquotient (Y.base bot_le) := by
  obtain ⟨_, Y, hy, hs⟩ := hc.descend hx
  obtain ⟨a, A, ha, haw, h⟩ := hs.exists_pure (hg Y hy).weights bot_le (by rfl) hw
  exact ⟨a, A, (hc.tens ⊥).subquotient hy ha, haw, h⟩

lemma allSys_polarizable
    (hp : AllRat geo (fun _ _ _ X => ∀ w, X.PureWeight RI.hod w →
      X.Polarizable (.hod weilParam) (t.linePow (-w)))) :
    AllSys geo (fun _ _ _ _ _ X => ∀ w, X.PureWeight RI.hod w →
      X.Polarizable (.hod weilParam) ((t.base bot_le).linePow (-w))) := by
  intro K _ _ _ _ X hx w hw
  obtain ⟨_, Y, hy, hyw, hs⟩ := hc.descend_pure hg hx hw
  rw [← RSys.base_linePow]
  refine .subquotient ?_ hs
  exact .restrict bot_le (hp Y hy w hyw)

end GeoClosed


namespace G

lemma Basic.descend_pure [NumberField K] (hb : Basic geo t)
    (hx : geo K X) (hw : X.PureWeight RI.hod w) :
    ∃ (m : FI) (Y : Sys ⊥ m), geo ⊥ Y ∧ Y.PureWeight RI.hod w ∧ X.Subquotient (Y.base bot_le) :=
  hb.toGeoClosed.descend_pure (fun X => hb.weights X) hx hw

variable [NumberField K] {φ : Phi}

lemma Geometry.crPure_general (hg : Geometry geo t φ)
    (hx : geo K X) (hw : X.PureWeight RI.hod w) : X.CrPure φ w := by
  obtain ⟨_, Y, hy, hyw, hs⟩ := hg.descend_pure hx hw
  exact ((hg.crPure Y hy w hyw).base (hg.crFixed Y hy) bot_le).subquotient (hg.valid K) hs

lemma Geometry.crBoundedDeg_general (hg : Geometry geo t φ) (hx : geo K X) :
    X.CrBoundedDeg φ := by
  obtain ⟨_, Y, hy, hs⟩ := hg.descend hx
  exact ((hg.crBoundedDeg Y hy).base (hg.crFixed Y hy) bot_le).subquotient (hg.valid K) hs

end G
end MumfordTate
end OAI.NumberTheory.Transcendence
