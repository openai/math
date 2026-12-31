module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Fold

/-! # Different factors -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

local notation "Paths" => pair p k [x, y] [y, x]

local notation "fst" => pair.fst p k [x, y] [y, x]

variable (hf : x.factor ≠ y.factor)
include hf

lemma fst_iso (hy : y.rank = 1) : IsIso fst := by
  have : Zariski Paths := paths_zariski
  have : IsPerfect p Paths := PerfectLocal.isPerfect p
  refine PerfectEquiv.isIso (p := p) (f := enter p k x y false) ?_
  intro A _
  have b (M N : Lat p n A) : Band x y true M N ↔ M = N := by
    simp [band_true, share, hf.symm, span_zero]
  have e (a : Paths A) : atL (stepOut p k x y (!false)) a =
      atL (choice p k x y false) ((enter p k x y false).app a) := by
    rw [choice_enter]; exact (b ..).mp (out_band a)
  constructor
  · intro a a' h
    exact paths_ext h (by rw [e, e, h])
  · intro u
    have m : Span y.down 1 (atL (input p k x y true) ((root p k x y false).app u))
        (atL (choice p k x y false) u) := by
      rw [(b ..).mp (input_band _)]
      exact host_span hy u
    obtain ⟨a, rfl, _⟩ := paths_exists hy u _ m ((b ..).mpr rfl).swap
    exact ⟨a, rfl⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  {p k x y}

lemma Fold.graph (z : Fold p k x y) :
    ∃ (f : chain p k [x, y] ⟶ chain p k [y, x]) (e : f ≫ ends .. = ends ..),
      z.result = Corr.graph f e := by
  have := fst_iso p k x y hf z.rank
  let f := inv fst ≫ pair.snd ..
  have e : f ≫ ends .. = ends .. := by
    unfold f
    rw [Category.assoc, ← pair.condition, IsIso.inv_hom_id_assoc]
  refine ⟨f, e, ?_⟩
  have g : inv fst = Corr.graphMap f e := IsIso.inv_eq_of_inv_hom_id rfl
  have : IsIso (Corr.graphMap f e) := g ▸ inferInstanceAs (IsIso (inv fst))
  have m : fst ≫ Corr.graphMap f e = 𝟙 _ := by rw [← g, IsIso.hom_inv_id]
  erw [Corr.graph, ← A.one_def, ← z.turn.2.2, post_post _ z.fstProp (.iso _) z.fstProp.rep
    _ _ (by rw [m, Category.id_comp])]
  simp only [m]
  exact (post_id _ z.fstProp.rep).symm

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
