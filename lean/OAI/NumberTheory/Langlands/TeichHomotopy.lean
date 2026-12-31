module

public import OAI.NumberTheory.Langlands.LatticeModifications.TeichOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.AG.Cyclic
import OAI.NumberTheory.Langlands.MeadowIso
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen
import OAI.NumberTheory.Langlands.AG.Op.Strong.Inherit

/-! # Homotopy on a pointed open -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatAPI k] [OpenSurjAPI k] {X Y Z : Space k} {f : Y ⟶ X} {g : Z ⟶ Y}

lemma BHomotopy.open_section (hf : BHomotopy f) (hg : OpenImm g)
    {i : X ⟶ Z} (e : i ≫ g ≫ f = 𝟙 X) :
    BHomotopy (g ≫ f) := by
  obtain ⟨α,d,h⟩ := hf
  have w := h.toStrong.thenAs hg.bsmooth.strong rfl
  refine ⟨_,_,w, ?_⟩
  intro T U _ a b c s
  have ei : (a ≫ i) ≫ g ≫ f = 𝟙 T ≫ a := by simp [e]
  constructor
  · rw [← Op.base_eval]
    exact (w.base s).eval_injective (s.lift_snd _ _ ei)
  · have r := pb.isPullback f a
    obtain ⟨q,t,m⟩ := split_pb s r
    have := h.rep r
    have := w.rep s
    intro x
    obtain ⟨y,p⟩ := OpenSurjAPI.res (hg.base t) x
    obtain ⟨z,rfl⟩ := (h.bijective r).surjective y
    refine ⟨z, ?_⟩
    rw [Op.thenAs_act _ _ h.rep hg.bsmooth.rep r t m, ← Op.base_eval (flatOp g),
      flatOp_base hg.bsmooth.flat]
    exact p

end OAI.NumberTheory.Langlands.AG
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
open AG Space

variable (G : Ground) (n : ℕ) (E : Type) [Finite E]
  [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [FlatAPI G.k]
  [OpenSurjAPI G.k] [G.Basis]

lemma teich_homotopy (l : ℕ) : BHomotopy (teich G.p G.k n E l).toPt := by
  let ι := Teich.Index n E l
  let := Fintype.ofFinite E
  let u : teich G.p G.k n E l ⟶ G.meadow ι :=
    Hom.perfection _ (Teich.openSub ..).ι ≫ inv (G.meadowPerf _)
  have h : OpenImm u :=
    ((Teich.openImm ..).perfection _).comp (OpenImm.of_isIso _)
  exact (G.meadow_homotopy ι).bhomotopy.open_section h (i := teich.origin ..)
    (Subsingleton.elim ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
