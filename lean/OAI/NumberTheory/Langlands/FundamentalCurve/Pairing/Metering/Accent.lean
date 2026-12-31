module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Engraves

/-! # Single-leg placements -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
variable {m : Metering K}

namespace Metering

/-- A symbol witness for a pure leg section and unary mark. -/
def Accent (m : Metering K) {B : CommAlgCat.{0} k} (f : K.A (K.ord 1) ⟶ B) {d : Deco B}
    (v : K.H) (s : d.O) : Prop :=
  ∃ x : ℕ → Phi (K.A (K.ord 1)),
    Tendsto (fun j => (m.marking _).put (x j)) atTop (𝓝 ((m.marking _).embed v)) ∧
    ∃ z : Symbol d, z.realize = s ∧ ∀ j, z j = Phi.map f (x j)

def Accents (m : Metering K) {d : Deco (K.A (K.ord n))} (g : K.V n → d.O) : Prop :=
  ∀ i : Fin n, ∃ r : K.g.Plan (((K.ord n).c.coord i).toOne),
    ∀ v, m.Accent (CommAlgCat.ofHom (K.g.map r)) v (g (Legs.single ℝ i v))

variable {d : Deco (K.A (K.ord 1))}

theorem accent {v : K.H} {s : d.O}
    (h : (K.full (K.ord 1)).Engraves m (Legs.single ℝ 0 v) s) : m.Accent (𝟙 _) v s := by
  obtain ⟨z,⟨p,hp,lim⟩,-,e⟩ := h
  refine ⟨fun j => (p j).1 0,?_,z,e,fun j => ?_⟩
  · rw [Marking.vector_single] at lim
    simpa only [Legs.single_apply, ↓reduceIte, Function.comp_def, Marking.point_apply] using
      ((PiLp.continuous_apply 2 _ 0).tendsto _).comp lim
  · rw [← hp]
    change Phi.map (𝟙 _) (K.total _ _) = _
    simp [Kit.total_apply]

theorem accents {g : K.V 1 → d.O}
    (h : ∀ x, (K.full (K.ord 1)).Engraves m x (g x)) : m.Accents g := by
  intro i
  obtain rfl : i = 0 := Subsingleton.elim ..
  have e : (((K.ord 1).c.coord 0).toOne) = 𝟙 _ := by
    ext j : 1; obtain rfl : j = 0 := Subsingleton.elim ..
    rfl
  rw [e]
  obtain ⟨r,hr⟩ : ∃ r : K.g.Plan (𝟙 (K.ord 1).c), K.g.map r = AlgHom.id _ _ := by
    unfold Game.map Game.Plan
    rw [Game.subst_id]
    exact ⟨(1 : (K.g.stage _).Rows), AlgHom.ext ((K.g.stage _).rowMap_one)⟩
  refine ⟨r,fun v => ?_⟩
  rw [hr]
  exact accent (h _)

theorem accent_map [HaveOmega k] {v : K.H} {s : d.O}
    (h : (K.full (K.ord 1)).Engraves m (Legs.single ℝ 0 v) s)
    {B : CommAlgCat.{0} k} {d' : Deco B} {f : K.A (K.ord 1) ⟶ B}
    (a : d.Hom d' f) :
    m.Accent f v (a.omap s) := by
  obtain ⟨x,hx,z,rfl,e⟩ := accent h
  refine ⟨x,hx,Symbol.map a z,(a.omap_symbol z).symm,fun j => ?_⟩
  change Phi.map f (z j) = _
  rw [e,Phi.map_id]

end Metering
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
