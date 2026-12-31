module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI

/-!
# Exchange probe

Interface for analyticity of a samplewise exchanged path.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Setback

open AlgebraicGeometry.Langlands

open Wall

variable {G : Ground} {F : FieldOver G} {Q Q' : Osc F} {n : ℕ} {E : Type}

/-- Lattices over one of these scalar algebras. -/
abbrev CL (Q : Osc F) (n : ℕ) (E : Type) := Coset n E Q.W Q.Frame
/-- Base change of lattices. -/
abbrev clMap (f : Osc.Hom Q Q') : CL Q n E → CL Q' n E :=
  Coset.map f.w f.frame f.frame_algebraMap

/-- Close up through some positive depth. -/
def near (x y : CL Q n E) : Prop :=
  ∃ d : ℝ, 0 < d ∧ Coset.Close (Q.depth d) x y

/-- Base change of a tag. -/
abbrev under (Q : Osc F) (γ : Tag G.p F.K) : Tag G.p Q.B :=
  γ.map Q.incl.ball Q.incl.depthBound

/-- Two steps of lattice modification over the spectral perfection, at
separated tags. The endpoints X,Z are near their constant specializations.
At every sample we can go between these endpoints in exchanged order.
If the exchanged middle lattices T are each near the reference one,
there is an analytic family with these samples and the exchanged steps.
The resulting middle lattice W is also near its constant specialization.
-/
def Probe : Prop :=
  ∀ {G : Ground} {F : FieldOver G} {n : ℕ} {E : Type} {x y : Step n E}
    {γ α : Tag G.p F.K} {t : unitBall F.K},
    Exchange.Separates γ α t →
    ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A],
      let Q := F.perf A
      ∀ {X Y Z : CL Q n E} (o : A →ₐ[F.K] F.K)
        (T : (A →ₐ[F.K] F.K) → CL F.osc n E),
        near X (clMap Q.incl (clMap (F.eval o) X)) →
        near Z (clMap Q.incl (clMap (F.eval o) Z)) →
        x.Modifies (under Q γ).z X Y → y.Modifies (under Q α).z Y Z →
        (∀ z, near (T z) (T o)) →
        (∀ z, y.Modifies α.z (clMap (F.eval z) X) (T z)) →
        (∀ z, x.Modifies γ.z (T z) (clMap (F.eval z) Z)) →
        ∃ W, y.Modifies (under Q α).z X W ∧ x.Modifies (under Q γ).z W Z ∧
          (∀ z, clMap (F.eval z) W = T z) ∧ near W (clMap Q.incl (T o))

lemma clMap_incl (f : Osc.Hom Q F.osc) (x : CL F.osc n E) :
    clMap f (clMap Q.incl x) = x := by
  unfold CL at x
  cases x
  unfold clMap
  rw [Coset.map_mk, Coset.map_mk, ← Gauge.map_comp_apply, ← Osc.Hom.frame_comp,
      Osc.Hom.comp_incl, Osc.Hom.incl_osc, Osc.Hom.frame_id, Gauge.map_id_apply]

variable {x y z : CL Q n E}

lemma near.refl (x : CL Q n E) : near x x := ⟨1, one_pos, Coset.Close.refl ..⟩

lemma near.symm (h : near x y) : near y x := by
  obtain ⟨_, hd, h⟩ := h
  exact ⟨_, hd, h.symm⟩

lemma near.trans (h : near x y) (g : near y z) : near x z := by
  obtain ⟨_, hd, h⟩ := h
  obtain ⟨_, he, g⟩ := g
  exact ⟨_, lt_min hd he,
    (h.mono (Q.depth_anti (min_le_left ..))).trans (g.mono (Q.depth_anti (min_le_right ..)))⟩

lemma near.map (h : near x y) (f : Osc.Hom Q Q') : near (clMap f x) (clMap f y) := by
  obtain ⟨_, hd, h⟩ := h
  exact ⟨_, hd, h.map _ _ _ (f.frame_depth _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Setback
