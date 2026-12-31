module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit

/-!
# Shifts on charts with the same kit

Pure context substitutions and pure movements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory

variable {k : Type} [Field k] {n m : ℕ}
  (K : Kit k) (b : Bunch K.G.Z n) (c : Bunch K.G.Z m)
  (u : (K.ord m).c ⟶ (K.ord n).c)

namespace Kit

/-- Route of a substitution on ordinary bunches. -/
def route : Route K K n m where
  proj := .id _
  proj_scale _ := rfl
  leg i := (u.label i).leg
  z i := (u.label i).z
  includeH := .id

theorem route_act (p : K.Pose m) : (K.route u).act p = u.act p := rfl

@[simp] theorem route_id_act (p : K.Pose n) : (K.route (𝟙 _)).act p = p := funext fun _ => one_mul _

theorem diag_act (p : K.Pose n) : b.diag.act p = p ∘ b.idx :=
  funext fun _ => one_mul _

/-- Shift of an ordinary chart substitution, more generally a substitution
respecting the cluster numbering in the sense of the given commuting square.
The record specifies row placement. -/
def record (v : c.c ⟶ b.c) (hv : c.diag ≫ v = u ≫ b.diag)
    (r : K.g.Plan v) : Shift K K b c where
  toRoute := K.route u
  f := CommAlgCat.ofHom (K.g.map r)
  word _ := ⟨_, fun _ ha => (K.g.subst v).map_mem ha r⟩
  wire := K.g.model.move ((K.g.subst v).wireMove r)
  eval p a := by
    change K.g.read (p ∘ c.idx) (K.g.map r a) = _
    rw [K.g.read_map, ← K.diag_act, ← Context.comp_act, hv, Context.comp_act, K.diag_act]
    rfl

/-- Ordinary chart shift. -/
def ordinary (r : K.g.Plan u) : Shift K K (K.ord n) (K.ord m) :=
  K.record _ _ u u
    (show 𝟙 _ ≫ u = u ≫ 𝟙 _ from (Category.id_comp u).trans (Category.comp_id u).symm) r

/-- Column shift from ordinary to clustered. -/
def column (pos : Fin n → Fin b.c.n) (hp : ∀ i, b.idx (pos i) = i)
    (r : K.g.Plan (b.column pos)) : Shift K K (K.ord n) b :=
  K.record _ _ (𝟙 _) _ ((b.diag_column pos hp).trans
    (show 𝟙 _ = 𝟙 _ ≫ 𝟙 _ from (Category.comp_id _).symm)) r

/-- Row injection. -/
def row (r : (K.g.stage b.c).Rows) : Shift K K b b where
  toRoute := K.route (𝟙 _)
  f := CommAlgCat.ofHom ((K.g.stage b.c).rowMap r)
  word _ := ⟨_, fun _ ha => (K.g.stage b.c).rowMap_mem ha r⟩
  wire := K.g.model.move ((K.g.stage b.c).rowMove r)
  eval p a := by rw [K.route_id_act]; rfl

end Kit
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
