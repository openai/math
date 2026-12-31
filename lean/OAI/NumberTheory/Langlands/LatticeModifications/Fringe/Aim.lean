module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Light
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import Mathlib.Topology.NoetherianSpace

/-!
# Finitely many pair tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {k : Type} [Field k] {X : Space k}

def spot (x : Dot X) : X.Pt := point x ⊥

variable {H : Line X} {E : Dot X → Dot X → Prop}

@[simp]
theorem spot_mem (s : Note H) (x : Dot X) :
    spot x ∈ s.nonvanishing ↔ val s x ≠ 0 :=
  Sec.point_mem_nonvanishing_frame s (pivot H x) _

namespace Ray

theorem open_sees (r : Ray H E) :
    ∃ S : Set (X ×ₛ X).Pt, IsOpen S ∧ ∀ x y, spot (X := X ×ₛ X) (x,y) ∈ S ↔ r.Sees x y := by
  let A : X ×ₛ X ⟶ X := prod.fst
  let B : X ×ₛ X ⟶ X := prod.snd
  let t : ((H.pull A).mul (H.pull B)).sheaf.Sec :=
    (r.s.pull A).tensor (r.t.pull B) - (r.t.pull A).tensor (r.s.pull B)
  refine ⟨t.nonvanishing, t.isOpen_nonvanishing ?_, ?_⟩

  · exact Line.isLine _ |>.isBundle
  · intro x y
    let a : (H.pull A).Frame (x,y) := ⟨(pivot H x).coeffL⟩
    let b : (H.pull B).Frame (x,y) := ⟨(pivot H y).coeffL⟩
    refine (Sec.point_mem_nonvanishing_frame t (a.mul b) _).trans ?_
    change (a.mul b).coeff (t.eval _) ≠ 0 ↔ _
    unfold t
    erw [Sec.eval_sub, Line.Frame.coeff_sub, sub_ne_zero, Sec.eval_tensor, Sec.eval_tensor,
      Line.Frame.coeff_mul, Line.Frame.coeff_mul]
    rfl

open TopologicalSpace

private theorem catch_finitely {T I : Type*} [TopologicalSpace T] [NoetherianSpace T]
    (s : I → Set T) (hs : ∀ i, IsOpen (s i)) :
    ∃ f : Finset I, ∀ i x, x ∈ s i → ∃ j ∈ f, x ∈ s j := by
  obtain ⟨f,h⟩ := (NoetherianSpace.isCompact (⋃ i, s i)).elim_finite_subcover s hs le_rfl
  refine ⟨f, ?_⟩
  intro i x hx
  obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp (h (Set.mem_iUnion.mpr ⟨i,hx⟩))
  exact ⟨j,hj,hx⟩

theorem finite_tests [NoetherianSpace (X ×ₛ X).Pt] (h : Lit H E) :
    ∃ (I : Type) (_ : Fintype I) (r : I → Ray H E),
      ∀ x y, ∃ i, val (r i).s x ≠ 0 ∧ (¬ E x y → (r i).Sees x y) := by
  classical
  choose r nz see using (fun i : Dot X × Dot X => aim h i.1 i.2)
  let fst : X ×ₛ X ⟶ X := prod.fst
  let s i := ptMap fst ⁻¹' (r i).s.nonvanishing
  have os (i) : IsOpen (s i) :=
    ((r i).s.isOpen_nonvanishing (Line.isLine _ |>.isBundle)).preimage (continuous_ptMap _)
  have ms (x y : Dot X) i : spot (X := X ×ₛ X) (x,y) ∈ s i ↔ val (r i).s x ≠ 0 := by
    dsimp only [s]
    erw [Set.mem_preimage, spot, ptMap_point]
    exact spot_mem (r i).s x
  choose t ot mt' using (fun i => (r i).open_sees)
  obtain ⟨f,hf⟩ := catch_finitely s os
  obtain ⟨g,hg⟩ := catch_finitely _ fun i => (os i).inter (ot i)
  refine ⟨↥f ⊕ ↥g, inferInstance, Sum.elim (fun i => r i) (fun i => r i), ?_⟩
  intro x y
  have m := (ms x y (x,y)).mpr (nz (x,y))
  by_cases hxy : E x y
  · obtain ⟨i,hif,hi⟩ := hf _ _ m
    exact ⟨Sum.inl ⟨i,hif⟩, (ms _ _ _).mp hi, fun h => (h hxy).elim⟩
  · obtain ⟨i,hig,hi,k⟩ := hg (x,y) _ ⟨m, (mt' _ _ _).mpr (see _ hxy)⟩
    exact ⟨Sum.inr ⟨i,hig⟩, (ms _ _ _).mp hi, fun _ => (mt' _ _ _).mp k⟩

end Ray

open TopologicalSpace

structure Flash {J : Type} (f : J → Note H) (E : Dot X → Dot X → Prop) : Prop where
  cover (x) : ∃ j, val (f j) x ≠ 0 ∧ ∀ z, E x z → val (f j) z ≠ 0
  split {x y} (u : k) : u ≠ 0 → (∀ j, val (f j) y = u * val (f j) x) → E x y

theorem Lit.flash [NoetherianSpace (X ×ₛ X).Pt] (h : Lit H E) :
    ∃ (J : Type) (_ : Fintype J) (f : J → Note H), Flash f E := by
  obtain ⟨I, hI, r, hr⟩ := Ray.finite_tests h
  let f : I × Bool → Note H := fun (i,b) => if b then (r i).t else (r i).s
  refine ⟨I × Bool,inferInstance,f,?_,?_⟩
  · intro x
    obtain ⟨i,hi,_⟩ := hr x x
    exact ⟨(i,false),hi,fun y hxy e => hi (((r i).sync x y hxy).mpr e)⟩
  · intro x y u _ e
    by_contra hxy
    obtain ⟨i,-,hy⟩ := hr x y
    apply hy hxy
    change val (f (i,false)) x * val (f (i,true)) y = val (f (i,true)) x * val (f (i,false)) y
    rw [e (i,true),e (i,false)]
    ac_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
