module

import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Bundle
public import OAI.NumberTheory.Langlands.AG.Acyclic

/-! # Arrow translations on isomorphism bundles -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {l : ℕ∞} {T W : Space k}
  {i o : T ⟶ latSpace p k n E} {j : W ⟶ T} {c : W ⟶ isoJet p k n E l}
  (s : IsPullback c j (ends ..) (prod.lift i o)) (a : T ⟶ isoJet p k n E l)

section
variable (x y : T ⟶ isoJet p k n E l)

lemma undo_left (h) :
    comp (x ≫ reverse ..) (comp x y h) (by simp) = y := by
  rw [← assoc _ _ _ (by simp) h]
  simp only [ reverse_comp, ← Category.assoc, refl_comp]

lemma redo_left (h) :
    comp x (comp (x ≫ reverse ..) y h) (by simp) = y := by
  simpa using undo_left (x ≫ reverse ..) y h

variable (e : a ≫ tgt .. = i)
include s e

omit [Finite E] in
lemma link_left :
    (j ≫ a) ≫ tgt .. = c ≫ src .. := by
  rw [Category.assoc, e]
  exact congrArg (· ≫ prod.fst) s.w.symm

lemma pull_left :
    IsPullback (comp (j ≫ a) c (link_left s a e)) j (ends ..)
      (prod.lift (a ≫ src ..) o) := by
  refine .mk' (prod.hom_ext ?_ ?_) ?_ ?_
  · simp
  · simp; exact congrArg (· ≫ prod.snd) s.w
  · intro _ u v hu hv
    apply s.hom_ext _ hv
    simp only [precomp_comp, ← Category.assoc, hv] at hu
    rw [← undo_left ((v ≫ j) ≫ a) (u ≫ c), ← undo_left ((v ≫ j) ≫ a) (v ≫ c)]
    · simp only [hu]
    · simp only [Category.assoc, e]
      exact congrArg (fun z => v ≫ z ≫ prod.fst) s.w.symm
    · rw [←hv]
      simp only [Category.assoc, e]
      exact congrArg (fun z => u ≫ z ≫ prod.fst) s.w.symm
  · intro _ x y h
    obtain ⟨z,hz,e'⟩ := s.exists_lift
      (comp ((y ≫ a) ≫ reverse ..) x (by simp; exact congrArg (· ≫ prod.fst) h.symm))
      y (by
        apply prod.hom_ext <;> simp [e]
        exact congrArg (· ≫ prod.snd) h)
    refine ⟨z,?_,e'⟩
    simp only [precomp_comp, hz, ← Category.assoc, e', redo_left]


variable [BM (Space k)] [Biv (Space k)]

lemma base_left (h : BAcyclic (tgt p k n E l)) (r : BRep j) (θ : Op (ends ..)) :
    θ.base (pull_left s a e) = θ.base s := by
  obtain ⟨D,b,d,S⟩ := obtain_pb (tgt p k n E l) i
  obtain ⟨Z,g,q,Q⟩ := obtain_pb j d
  have L : IsPullback (g ≫ c) q (ends ..) (prod.lift (d ≫ i) (d ≫ o)) := Q.paste_horiz s
  obtain ⟨β, eβ⟩ := ((h.base S).bijective r Q).2 (θ.base (pull_left L b S.w))
  have claim (a : T ⟶ isoJet p k n E l) (e : a ≫ tgt .. = i) :
      β = θ.base (pull_left s a e) := by
    obtain ⟨u,eu,eu'⟩ := S.exists_lift a (𝟙 T) e
    obtain ⟨z,ez,ez'⟩ := Q.exists_lift (𝟙 W) (j ≫ u) (by simp [eu'])
    have R : IsPullback z j q u := .of_right (by
      rw [ez,eu']; exact .id_horiz _) ez' Q
    have eq : u ≫ prod.lift (b ≫ src ..) (d ≫ o) =
        prod.lift (a ≫ src ..) o :=
      prod.hom_ext (by simp; rw [←Category.assoc,eu])
        (by simp; rw [←Category.assoc,eu', Category.id_comp])
    have aeq : z ≫ q ≫ b = j ≫ a := by rw [← Category.assoc, ez', Category.assoc, eu]
    have ceq : z ≫ g ≫ c = c := by rw [← Category.assoc, ez, Category.id_comp]
    change β.base Q = _ at eβ
    simpa only [Op.base_base,ez,eu',Op.base_id,eq,precomp_comp,aeq,ceq]
      using congrArg (fun t => Op.base t R) eβ
  rw [← claim a e]
  simpa only [Category.assoc i, refl_src, Category.comp_id, ← Category.assoc j,
    refl_comp] using claim (i ≫ refl ..) (by simp)

end


section
variable (x y : T ⟶ isoJet p k n E l)

lemma undo_right (h) :
    comp (comp y x h) (x ≫ reverse ..) (by simp) = y := by
  rw [assoc _ _ _ h (by simp)]
  simp only [ comp_reverse, ← Category.assoc, comp_refl]

lemma redo_right (h) :
    comp (comp y (x ≫ reverse ..) h) x (by simp) = y := by
  simpa using undo_right (x ≫ reverse ..) y h

variable (e : a ≫ src .. = o)
include s e

omit [Finite E] in
lemma link_right :
    c ≫ tgt .. = (j ≫ a) ≫ src .. := by
  rw [Category.assoc, e]
  exact congrArg (· ≫ prod.snd) s.w

lemma pull_right :
    IsPullback (comp c (j ≫ a) (link_right s a e)) j (ends ..)
      (prod.lift i (a ≫ tgt ..)) := by
  refine .mk' (prod.hom_ext ?_ ?_) ?_ ?_
  · simp; exact congrArg (· ≫ prod.fst) s.w
  · simp
  · intro _ u v hu hv
    apply s.hom_ext _ hv
    simp only [precomp_comp, ← Category.assoc, hv] at hu
    rw [← undo_right ((v ≫ j) ≫ a) (u ≫ c), ← undo_right ((v ≫ j) ≫ a) (v ≫ c)]
    · simp only [hu]
    · simp only [Category.assoc, e]
      exact congrArg (fun z => v ≫ z ≫ prod.snd) s.w
    · rw [←hv]
      simp only [Category.assoc, e]
      exact congrArg (fun z => u ≫ z ≫ prod.snd) s.w
  · intro _ x y h
    obtain ⟨z,hz,e'⟩ := s.exists_lift
      (comp x ((y ≫ a) ≫ reverse ..) (by simp; exact congrArg (· ≫ prod.snd) h))
      y (by
        apply prod.hom_ext <;> simp [e]
        exact congrArg (· ≫ prod.fst) h)
    refine ⟨z,?_,e'⟩
    simp only [precomp_comp, hz, ← Category.assoc, e', redo_right]


variable [BM (Space k)] [Biv (Space k)]

lemma base_right (h : BAcyclic (src p k n E l)) (r : BRep j) (θ : Op (ends ..)) :
    θ.base (pull_right s a e) = θ.base s := by
  obtain ⟨D,b,d,S⟩ := obtain_pb (src p k n E l) o
  obtain ⟨Z,g,q,Q⟩ := obtain_pb j d
  have L : IsPullback (g ≫ c) q (ends ..) (prod.lift (d ≫ i) (d ≫ o)) := Q.paste_horiz s
  obtain ⟨β, eβ⟩ := ((h.base S).bijective r Q).2 (θ.base (pull_right L b S.w))
  have claim (a : T ⟶ isoJet p k n E l) (e : a ≫ src .. = o) :
      β = θ.base (pull_right s a e) := by
    obtain ⟨u,eu,eu'⟩ := S.exists_lift a (𝟙 T) e
    obtain ⟨z,ez,ez'⟩ := Q.exists_lift (𝟙 W) (j ≫ u) (by simp [eu'])
    have R : IsPullback z j q u := .of_right (by
      rw [ez,eu']; exact .id_horiz _) ez' Q
    have eq : u ≫ prod.lift (d ≫ i) (b ≫ tgt ..) =
        prod.lift i (a ≫ tgt ..) :=
      prod.hom_ext (by simp; rw [←Category.assoc,eu', Category.id_comp])
        (by simp; rw [←Category.assoc,eu])
    have aeq : z ≫ q ≫ b = j ≫ a := by rw [← Category.assoc, ez', Category.assoc, eu]
    have ceq : z ≫ g ≫ c = c := by rw [← Category.assoc, ez, Category.id_comp]
    change β.base Q = _ at eβ
    simpa only [Op.base_base,ez,eu',Op.base_id,eq,precomp_comp,aeq,ceq]
      using congrArg (fun t => Op.base t R) eβ
  rw [← claim a e]
  simpa only [Category.assoc o, refl_tgt, Category.comp_id, ← Category.assoc j,
    comp_refl] using claim (o ≫ refl ..) (by simp)

end


omit [Finite E] in
instance : IsIso (reverse p k n E l) := ⟨_, reverse_reverse, reverse_reverse⟩

omit [Finite E] in
lemma acyclic_tgt [BM (Space k)] [Biv (Space k)]
    (h : BAcyclic (src p k n E l)) : BAcyclic (tgt p k n E l) := by
  rw [← reverse_src]
  exact (BAcyclic.of_iso _).comp h

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
