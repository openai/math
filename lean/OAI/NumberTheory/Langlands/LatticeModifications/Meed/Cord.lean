module

public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Interval
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.QC.DenseTest

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Cylinder invariance -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space QC _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k}

def element (k : Type) [CommRing k] : Space k :=
  ⟨fun A => A, fun f => f, fun _ => rfl, fun _ _ _ => rfl⟩

def cord : Space k := (element k).onCore p

instance : PerfectLocal p (cord p k) :=
  inferInstanceAs (PerfectLocal p ((element k).onCore p))

variable {k}

lemma along (L : Line X) (z : (L.pull (prod.fst (Y := cord p k))).sheaf.Sec)
    {U : Set X.Pt} (h : z.nonvanishing = ptMap prod.fst ⁻¹' U)
    {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p] [IsAlgClosed K]
    (x : X (CommAlgCat.of k K)) :
    Eq (α := L.sheaf.obj x) (z.eval (x, (0 : core p (CommAlgCat.of k K))))
      (z.eval (x, (1 : core p (CommAlgCat.of k K)))) := by
  let A := CommAlgCat.of k K
  let j := inv (core.proj p A)
  let v (t : core p A) : L.sheaf.obj x := z.eval (x, t)
  change v 0 = v 1
  rw [← map_zero j.hom, ← map_one j.hom]
  let : CharP K p := ZeroCast.charP _ _
  obtain ⟨I, _, rig⟩ := Fringe.exists_interval_rich k K p
  let T := inv (core.proj p I.A) I.t
  have c a : inv (core.proj p I.A) ≫ core.map p (I.atK a) = I.atK a ≫ j := by
    rw [← cancel_mono (core.proj p A)]
    simp [j, core.map_proj]
  have d a : core.map p (I.atK a) T = j a :=
    (ConcreteCategory.congr_hom (c a) I.t).trans (congrArg j (I.value a))
  obtain ⟨e⟩ := Line.Frame.nonempty L x
  let g := (e.map I.ofK rfl).coeff (z.eval (_, T))
  have eg a : I.atK a g = e.coeff (v (j a)) := by
    have ex : X.map (I.atK a) (X.map I.ofK x) = x := by rw [← X.map_comp, I.base, X.map_id]
    have frame : (e.map I.ofK rfl).map (I.atK a) ex = e := by
      rw [Line.Frame.map_map]
      simp only [I.base, Line.Frame.map_id]
    unfold g
    erw [← Line.Frame.coeff_map _ _ ex, frame]
    exact congrArg e.coeff (z.naturality (I.atK a)
      (show (X ×ₛ cord p k).map _ (_, T) = (x, j a) from Prod.ext ex (d a)))
  have en a : I.atK a g = 0 ↔ point x ⊥ ∉ U := by
    have ha := z.nonvanishing_field (x, j a)
    erw [h, Set.mem_preimage, ptMap_point] at ha
    rw [eg, ← e.coeff_zero, e.coeff_injective.eq_iff]
    exact not_not.symm.trans (not_congr ha).symm
  exact e.coeff_injective ((eg 0).symm.trans
    ((rig inferInstance g (fun a => (en a).trans (en 0).symm)).trans (eg 1)))

omit [PerfectRing k p] in
lemma sec_ext {M : QC X} (h : M.IsBundle) (hr : Reduced X) (z w : M.Sec)
    (geo : ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p] [IsAlgClosed K]
      (x : X (CommAlgCat.of k K)), z.eval x = w.eval x) : z = w := by
  rw [← z.ofHom_hom, ← w.ofHom_hom]
  congr 1
  apply QC.hom_ext_dense hr h
  refine dense_univ.mono fun t _ => ?_
  induction t using Pt.inductionField with
  | point K x =>
    let f : CommAlgCat.of k K ⟶ CommAlgCat.of k (AlgebraicClosure K) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k K _)
    let := ZeroCast.algebra k (AlgebraicClosure K) p
    let : CharP (AlgebraicClosure K) p := ZeroCast.charP _ _
    refine ⟨_, X.map f x, ⊥, ?_, fun m => ?_⟩
    · rw [point_map]
      exact congrArg _ (Subsingleton.elim ..)
    rw [Sec.hom_app, Sec.hom_app, geo]

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
