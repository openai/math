module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Coiler.Fuse

/-! # Passage from raw shots on positive pads to functors -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT Shuttle _root_.CategoryTheory Rees DG

variable {I : Type} {M : Machine I}
variable {X : Type} [SmallCategory X]

section
variable {G : Grove M} {C : Type} [SmallCategory C] [Preadditive C]

/-- A prescription on edges respects arithmetic up to bare eye agreement. -/
structure Burnished (v : Viewer M) (ρ : G.graph.Rep C) : Prop where
  eq {a b} (f g : G.edge a b) :
    Glint G.hedge.st.U v f.shoot g.shoot → ρ.map f = ρ.map g
  zero {a b} (f : G.edge a b) :
    Glint G.hedge.st.U v f.shoot 0 → ρ.map f = 0
  add {a b} (f g k : G.edge a b) :
    Glint G.hedge.st.U v k.shoot (f.shoot + g.shoot) → ρ.map k = ρ.map f + ρ.map g
  id {a} (f : G.edge a a) :
    Glint G.hedge.st.U v f.shoot (.id _ _) → ρ.map f = 𝟙 _
  seq {a b c} (f : G.edge a b) (g : G.edge b c) (k : G.edge a c) :
    Glint G.hedge.st.U v k.shoot (f.shoot.seq g.shoot) → ρ.map k = ρ.map f ≫ ρ.map g
end
variable {p : Grain M.N → Prop} {H : Hedge M} {v : Viewer M}

structure Kick (H : Hedge M)
    (d : Yard H.st.U v H.region p → X → Prop) (G : Grove M) where
  obj : Pad d → G.V
  map (a b : Pad d) : Shoot M a.s.grain b.s.grain → (a.x ⟶ b.x) →
    Shoot M (G.grain (obj a)) (G.grain (obj b))

namespace Kick
variable {d : Yard H.st.U v H.region p → X → Prop} {G : Grove M}
variable (k : Kick H d G) [Preadditive X]

/-- Soundness via literal raw-shoot arithmetic on pulse-germs and
preservation of eye agreement. -/
structure Sound : Prop where
  hinge : Hinged H v
  legal (a b f u) : H.Legal f → G.hedge.Legal (k.map a b f u)
  glint (a b f g u) : Glint H.st.U v f g →
    Glint G.hedge.st.U v (k.map a b f u) (k.map a b g u)
  zero (a b u) :
    (k.map a b 0 u).Same G.hedge.st.U 0
  id (a) : (k.map a a (.id _ _) (𝟙 _)).Same G.hedge.st.U (.id _ _)
  seq (a b c f g u w) : H.Legal f → H.Legal g →
    (k.map a c (Shoot.seq f g) (u ≫ w)).Same G.hedge.st.U
      ((k.map a b f u).seq (k.map b c g w))
  addS (a b f g u) :
    (k.map a b (f + g) u).Same G.hedge.st.U (k.map a b f u + k.map a b g u)
  addX (a b f u w) :
    (k.map a b f (u + w)).Same G.hedge.st.U (k.map a b f u + k.map a b f w)
namespace Sound

variable {k} (s : k.Sound)

def edge (a b : Pad d) (f : H.Arrow a.s.grain b.s.grain) (u : a.x ⟶ b.x) :
    G.graph.edge (k.obj a) (k.obj b) :=
  ⟨k.map a b f.shoot u, s.legal _ _ _ _ f.legal⟩

variable {C : Type} [SmallCategory C] (ρ : G.graph.Rep C)

@[instance_reducible]
def coil : Coiler d C where
  obj a := ρ.obj (k.obj a)
  rel {a b} f u y := ∃ σ, Gleam (Hedge.Arrow.shoot σ) f ∧
    ρ.map (s.edge a b σ u) = y

variable [Preadditive C] {ρ}

lemma winds (h : Burnished v ρ) : (s.coil ρ).Sound where
  exists_rel f w u := by
    obtain ⟨σ, r⟩ := gleam_exists s.hinge (Yard.forward w) f
    exact ⟨_, σ, r, rfl⟩
  unique := by
    rintro a b f u _ _ ⟨σ, r, rfl⟩ ⟨τ, t, rfl⟩
    exact h.eq _ _ (s.glint _ _ _ _ _ (r.glint t))
  thin := by
    rintro a b u _ ⟨σ, r, rfl⟩
    exact h.zero _ ((s.glint _ _ _ _ _ (r.glint (Gleam.zero ..))).trans
      (.of_same (s.zero ..)))
  id a := by
    obtain ⟨σ, r⟩ := gleam_exists s.hinge (.refl _) (𝟙 a.s)
    exact ⟨σ, r, h.id _ ((s.glint _ _ _ _ _ (r.glint (.id _))).trans
      (.of_same (s.id _)))⟩
  seq := by
    rintro a b c f u g w _ _ ⟨σ, r, rfl⟩ ⟨τ, t, rfl⟩
    have fwd : a.s.Forward b.s := σ.legal.width
    obtain ⟨ζ, q⟩ := gleam_exists s.hinge (fwd.trans τ.legal.width) (f ≫ g)
    exact ⟨ζ, q, h.seq _ _ _ ((s.glint _ _ _ _ _ (q.glint (r.seq t))).trans
      (.of_same (s.seq _ _ _ _ _ _ _ σ.legal τ.legal)))⟩
  addS := by
    rintro a b f g u _ _ ⟨σ, r, rfl⟩ ⟨τ, t, rfl⟩
    obtain ⟨ζ, q⟩ := gleam_exists s.hinge σ.legal.width (f + g)
    exact ⟨ζ, q, h.add _ _ _ ((s.glint _ _ _ _ _ (q.glint (r.add t))).trans
      (.of_same (s.addS ..)))⟩
  addX := by
    rintro a b f u _ ⟨σ, r, rfl⟩ w
    exact ⟨_, ⟨σ, r, rfl⟩, σ, r, h.add _ _ _ (.of_same (s.addX ..))⟩

lemma lift_edge (h : Burnished v ρ)
    (a b : Pad d) (σ) (m : a ⟶ b) (r : Gleam (Hedge.Arrow.shoot σ) m.s) :
    (s.winds h).functor.map m = ρ.map (s.edge a b σ m.x) :=
  (s.winds h).arrow_rel ⟨σ, r, rfl⟩
end Sound
end Kick
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
