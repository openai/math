module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Mirror
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.Chern

/-! Detecting a discrepancy already on an exceptional fiber. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
open _root_.CategoryTheory AG Space Wall

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
  (hp : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x)

private lemma mid : chain.mid p k [] [y, x] [] = 𝟙 _ := by
  ext
  apply Path.ext_of_le
  intro i hi
  change i ≤ 2 at hi
  interval_cases i <;> rfl

section
variable {k} [ChowBM k] [Biv (Space k)] [Good (pt k)] [BMLaws (Space k)]
  [CycleAPI k] [ChowPointAPI k]
omit [IsAlgClosed k] in
private lemma pt_op (u : A (pt k)) : u.HasDegree 0 :=
  (pt_duality k).reflect_degree (j := 0) (by
    obtain ⟨r, h⟩ := ptClass_span.2 (u.eval (ptClass k))
    rw [← h]
    exact Submodule.smul_mem _ _ (ptClass_grade k))

omit [IsAlgClosed k] [Good (pt k)] [ChowPointAPI k] in
private lemma disjoint_grades [GradeLaw (Space k)] {T : Space k} {v : A T}
    (a : v.HasDegree 1) (b : v.HasDegree 0) : v = 0 := by
  apply A.ext
  intro U _ f t
  rw [map_zero]
  change _ = 0
  induction t using ch_induction with
  | cl x =>
    obtain ⟨_, h⟩ := (GradeLaw.split U).exists_proj (iDim x - 1)
    simpa using (h (a.cap f (cl_grade x))).symm.trans (h (b.cap f (cl_grade x)))
  | _ => simp [*]
end

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

omit [IsAlgClosed k] in
private lemma dual_ne {T : Space k} {L : QC.Line T} (h : c1 L.dual ≠ 0) :
    c1 L ≠ 0 := by
  obtain ⟨i⟩ := (QC.Line.cls_eq_iff ((L.dual.mul L).mul L) L).mp (by simp)
  intro e
  exact h (by simpa only [c1_mul, e, add_zero] using
    (c1_iso (L := (L.dual.mul L).mul L) (M := L) i))

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] in
private lemma snd_path (m : ℕ) :
    uGear.core p k σ [] [x, y] [y, x] [] m ≫ pair.snd .. =
      uGear.snd .. ≫ returnLeg.path .. := by
  rw [uGear.core, uGear.snd_path, Category.assoc, ← gear.snd_mid]
  erw [mid]
  simp

variable [Good (pt k)] [BMLaws (Space k)] [GradeLaw (Space k)]
  [CycleAPI k] [ChowPointAPI k]

private lemma obverse (fiber : Fiber p k hp) (d : QC.Line (chain p k [y, x]))
    (test : ∀ {T} (g : T ⟶ pair p k [x, y] [y, x]),
      (∃ pt, g ≫ pair.fst .. = T.toPt ≫ pt) →
      c1 ((ink p k).pull g) ≠ 0 → c1 (d.pull (g ≫ pair.snd ..)) ≠ 0) :
    Obverse p k hp d := by
  intro _ _ b _ _ _ P m k₀ k₁ w z h
  -- On this fiber the old chain becomes constant.
  obtain ⟨T, F, ⟨pt0, h0⟩, h1⟩ := fiber b P.one_le
  let u := w.play (chord p k hp).z
  have hf : (F ≫ u.map) ≫ uGear.fst .. =
      T.toPt ≫ pt0 ≫ (chord p k hp).z.old k₀ := by
    rw [Category.assoc, u.fst]
    exact (Category.assoc ..).symm.trans (by erw [h0, Category.assoc])

  -- Pull to it and derive a contradiction by testing the new d here.
  refine test ((F ≫ u.map) ≫ uGear.core ..) ?_ ?_ ?_
  · erw [Category.assoc (F ≫ _), (uGear.core_isPullback ..).w,
      ← Category.assoc (F ≫ _), hf, Category.assoc T.toPt]
    exact ⟨_, rfl⟩
  -- Ink class nonzero on the fiber by identification with vertical stamp.
  · apply dual_ne
    obtain ⟨i, _⟩ := u.scent.pull F
    intro c
    apply h1
    exact (c1_iso i.symm).trans c
  -- But if d-class some old pull then zero here by degree conflict!
  · erw [Category.assoc (F ≫ _), snd_path,
      ← Category.assoc _ (uGear.snd ..), Category.assoc F]
    rw [c1_pull]
    apply disjoint_grades ((c1_degree d).pull _)
    erw [A.pull_comp, A.pull_comp F, h, ← A.pull_comp,
      ← Category.assoc F, hf, A.pull_comp]
    exact (pt_op _).pull _

variable [JetOrientation p k 2 Unit] [ChainOrientation p k 2 Unit]
  [MarkerOrientation p k 2 Unit]

public theorem mirror_of (fiber : Fiber p k hp) (delta : Delta p k)
    (display : ∀ d, Returns p k d → Displays p k d) : Mirror p k hp := by
  obtain ⟨d, h, r⟩ := delta
  refine ⟨d, display _ h, obverse p k hp fiber d ?_⟩
  intro T g e h
  rw [r g e]
  exact smul_ne_zero (by decide) h

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
