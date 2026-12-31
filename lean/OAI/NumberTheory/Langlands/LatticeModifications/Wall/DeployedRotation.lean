module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Responds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deployed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match.Lever

/-!
# Deployment with literal rotation formula

On a comparison through the rotation Arch, this holds for any `Reflects` as in `Helm`.
The `relation` clause specifies the rule on actors: just rotate and truncate.
Thus the comparison to use in Wall between actual chamber models,
with this very portico geometry, admits deployment in this sense.
See `Deployed`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Ordnance Shape Model Portico

variable {R : Roster} {S : Shape R} {r : S.Rotor} {A : Ordnance S} {B : Ordnance r.dst}
  {O₁ : Layer S} {O₂ : Layer r.dst} {X : A.Cell O₁} {Y : B.Cell O₂}
  {V : Space R.k} {v : V ⟶ X.M.space}

/-- Comparison admits deployment, reading rotation explicitly. -/
structure Portico.DeployedRotation (Q : Portico X.M Y.M v) : Prop where
  high : (O₂.level : ℕ∞) ≤ O₁.level
  vertices {F : R.Alg} (x : V F) :
    O₂.base.app (Y.M.map.app (Q.tgt.app x)) =
      (r.dst.forget high).app ((r.matrix _).app (O₁.base.app (X.M.map.app (v.app x))))
  relation :
    ∃ rel : ArrowRule O₁ O₂ V, Q.Deployed r.input rel ∧
      ∀ {F : R.Alg} {q : S.inputs F} {x y a b}, rel q x y a b →
        b = Actor.lower high (r.actor (O₁.base.app (X.M.map.app (v.app x))) a)

namespace Portico.Reflects
open Canal Rotor.Match

variable {n : ℕ} {deep : O₂.level ≤ n} {ab : r.Match A B}
  {O : Layer S} {M : Model O A.T} {le : (n : ℕ∞) ≤ O.level}
  {Q : Portico X.M Y.M v} {σ : Shift X.M v M (𝟙 _)}

private lemma moved (σ : Shift X.M v M (𝟙 _)) {F : R.Alg} (x : V F) :
    (view M le).app (σ.via.app x) =
      (S.forget (le.trans σ.equivariant.le)).app (O₁.base.app (X.M.map.app (v.app x))) := by
  change (S.forget le).app (O.base.app (M.map.app (Hom.app (𝟙 M.space) (σ.via.app x)))) = _
  rw [source_vertices, forget_forget]

variable [LandAPI S] [ChartedAPI R.k] [LiningAPI R] [VNearAPI R.k]

theorem rotated (h : Q.Reflects (ebb _ (ab.aspect M le) deep) σ)
    (vm : M.Valid) (lm : M.Loose A.N) : Q.DeployedRotation := by
  refine ⟨h.ebb_level.trans (le.trans σ.equivariant.le), ?_, ?_⟩
  · intro F x
    rw [← h.target_vertices x]
    change (r.dst.forget h.ebb_level).app ((r.matrix n).app ((view M le).app (σ.via.app x))) = _
    rw [moved, r.matrix_forget, forget_forget]
  · obtain ⟨s⟩ := lm.flex
    refine ⟨_, h.deployment vm ?_ (ab.lever le s), ?_⟩
    · intro F t e
      obtain ⟨d,u⟩ := ab.offset t e
      refine ⟨d, funext fun j => ?_⟩
      obtain ⟨i,rfl⟩ := r.panel.surjective j
      rw [ab.mild.input_pow]
      exact (u i).symm
    · rintro F q x y a _ ⟨b,k,rfl⟩
      change Spun r M le .. at k
      rw [k.envoy_eq, envoy, moved, Actor.lower_lower, r.actor_lower]
      exact Actor.lower_lower ..

/-- Use for Canal rotations, where the arch uses a plain layer. -/
theorem deployed_rotation {k : ℕ} {e : (n : ℕ∞) ≤ k}
    {τ : Shift X.M v (A.trivial (.plain S k)) (𝟙 _)}
    (h : Q.Reflects (ebb _ (ab.aspect (A.trivial (.plain S k)) e) deep) τ)
    (a : A.Body) (g : (Layer.plain S k).Valid) : Q.DeployedRotation :=
  h.rotated (a.root _ g).1.toValid (a.root _ g).2

end Portico.Reflects

lemma Ordnance.Active.rotor_q {F : FieldOver R.toGround} {C : Scene S F} {D : Scene r.dst F}
    {t : unitBall F.K} (h : A.Active C t) (k : B.Active D t) (a : r.Agrees C D) (m : r.Mild) :
    r.input.app h.q = k.q := by
  apply k.deployed_q
  apply m.agrees_at a h.at_q
  intro i
  unfold Scene.qVal
  rw [m.input_pow]
  exact map_pow (core.proj R.p F.ring).hom _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
