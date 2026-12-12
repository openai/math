module

public import OAI.NumberTheory.Transcendence.Groups.Arith.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Model
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd

/-!
# Adelic levels

Use the finite adeles `Af` of ℚ as elsewhere (Modularity). For a rational algebraic
group G we use the Af-points: literally matrices cut out by all rational polynomial
equations. They form a group by `Group.Model`. Topology induced from entries of
matrices and their inverses. (The inverses matter as units are not open in Af.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Modularity

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Subgroup (GL n ℂ)}

/-- From G(R) to GL(R). -/
def coordsLift (G : Subgroup (GL n ℂ)) (R : Type) [Field R] [Algebra R ℂ] :
    subpoints G R →* GL n R :=
  let f : GL n R →* GL n ℂ := GeneralLinearGroup.map (algebraMap R ℂ)
  let j := G.subtype.comp (subpoints G R).subtype
  have hi : Function.Injective f := fun _ _ e =>
    Units.ext (Matrix.ext fun i k =>
      (algebraMap R ℂ).injective (congrArg (fun a => a.val i k) e))
  (MonoidHom.ofInjective hi).symm.toMonoidHom.comp (j.codRestrict f.range (fun x => x.prop))

@[simp] theorem map_coordsLift {R : Type} [Field R] [Algebra R ℂ] (g : subpoints G R) :
    GeneralLinearGroup.map (algebraMap R ℂ) (coordsLift G R g) = g.val.val := by
  let f : GL n R →* GL n ℂ := GeneralLinearGroup.map (algebraMap R ℂ)
  have hf : Function.Injective f := fun _ _ e =>
    Units.ext (Matrix.ext fun i j =>
      (algebraMap R ℂ).injective (congrArg (fun u => u.val i j) e))
  let y : f.range := ⟨g.val.val, g.property⟩
  change f ((MonoidHom.ofInjective hf).symm y) = y.val
  exact MonoidHom.apply_ofInjective_symm hf y

namespace DefinedOver

variable (h : DefinedOver ℚ (G : Set (GL n ℂ)))

/-- Af-points of a rational algebraic group. -/
abbrev afGroup (h : DefinedOver ℚ (G : Set (GL n ℂ))) : Subgroup (GL n Af) :=
  h.modelSubgroup Af

/-- Diagonal map G(ℚ) → G(Af). -/
def diagonal (h : DefinedOver ℚ (G : Set (GL n ℂ))) : subpoints G ℚ →* h.afGroup :=
  ((GeneralLinearGroup.map (algebraMap ℚ Af)).comp (coordsLift G ℚ)).codRestrict _ (by
    intro g
    have h' : IsModelPoint G (coordsLift G ℚ g) :=
      IsModelPoint.of_map _ (algebraMap ℚ ℂ).injective (by
        rw [map_coordsLift]; exact isModelPoint_of_mem g.val.prop)
    rw [afGroup, ← h.intModelSubgroup_eq]
    exact h'.map _)

variable {h}

/-- G(ℚ) ∩ a K a⁻¹. -/
def levelAt (K : Subgroup h.afGroup) (a : h.afGroup) : Subgroup G :=
  (K.comap ((MulAut.conj a⁻¹).toMonoidHom.comp h.diagonal)).map (subpoints G ℚ).subtype

theorem mem_levelAt {K : Subgroup h.afGroup} {a : h.afGroup} {g : G} :
    g ∈ levelAt K a ↔ ∃ hg, a⁻¹ * h.diagonal ⟨g,hg⟩ * a ∈ K := by
  simp [levelAt]

/-- Compact open level. -/
def IsLevel (K : Subgroup h.afGroup) : Prop :=
  IsCompact (K : Set h.afGroup) ∧ IsOpen (K : Set h.afGroup)

/-- Neatness condition for an adelic level: neatness of all component subgroups
(before restricting to the stabilizer of a connected domain). -/
def LevelNeat (K : Subgroup h.afGroup) : Prop :=
  ∀ a, Neat (levelAt K a)

end DefinedOver

class LevelTheory : Prop where
  arithmetic {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    {h : DefinedOver ℚ (G : Set (GL n ℂ))} {K : Subgroup h.afGroup}
    (hl : DefinedOver.IsLevel K) (a) : Arithmetic (DefinedOver.levelAt K a)
  exists_level {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
    (h : DefinedOver ℚ (G : Set (GL n ℂ))) :
    ∃ K : Subgroup h.afGroup, DefinedOver.IsLevel K ∧ DefinedOver.LevelNeat K

end OAI.NumberTheory.Transcendence.Groups
