module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.System
import OAI.NumberTheory.Transcendence.MixedTate.DA.Inclusion
import OAI.NumberTheory.Transcendence.MixedTate.DA.Boundary
import OAI.NumberTheory.Transcendence.MixedTate.DA.Compact
import OAI.NumberTheory.Transcendence.MixedTate.Tri.CellClasses

/-!
# Computing DA Hom

Provides a `System` by taking maps in effective motives.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OAI.NumberTheory.Transcendence

open MixedTate.DAK

namespace DA

open TestCoh

variable {k : Type} [Field k]


variable (A : Cell (SmFT k))

local notation "Y" => Cell.cellY (SmFT k)
local notation "M" => Functor.obj (πcell k)

lemma probe_compact (P : ℕ → PSh k) (i : ℤ) (z : H (M A) (Cx.sumF P) i) :
    ∃ (m : ℕ) (x : ∀ n, H (M A) (P n) i),
      z = ∑ n ∈ Finset.range m, map _ (Cx.sumF.ι P n) i (x n) := by
  let t := shiftFunctor (HoP k) i
  let hc := isColimitCofanMkObjOfIsColimit t _ _ (K_isColimit P)
  obtain ⟨s,x,h⟩ := (refines k).compact (thick_all A) hc z
  let m := s.sup id + 1
  exact ⟨m,x,(h (Finset.range m)
    (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)))).symm⟩

@[implicit_reducible] def mkProbe : Probe (SmFT k)ᵒᵖ where
  H := H (M A)
  map := map _
  map_id P i := by
    ext x
    rw [map_def, (proj k i).map_id, Category.comp_id]; rfl
  map_comp f g i := AddMonoidHom.ext (fun x => map_comp _ f g x)
  map_add f g i := by
    ext x
    rw [map_def, Functor.map_add, Preadditive.comp_add]; rfl
  δ := δ _
  les := les _
  δ_naturality s t a b c w e _ _ h := δ_nat _ s t a b c w e h
  qiso := bijective_qiso _
  compact := probe_compact A

def clas (P : PSh k) (i : ℤ) : (A.coh P).H i →+ H (M A) P i :=
  AddMonoidHom.mk' (fun x => (L k).map ((A.hoEval P i).symm x))
    (fun _ _ => by rw [map_add, (L k).map_add])

variable {A} {B : Cell (SmFT k)}

open DAgm hiding L

def pullProbe (f : (Q k).obj A ⟶ (Q k).obj B) (P : PSh k) (i : ℤ) :
    H (M B) P i →+ H (M A) P i :=
  AddMonoidHom.mk' ((inclusion k).map f ≫ ·) (fun _ _ => Preadditive.comp_add ..)

lemma pullProbe_def (f : (Q k).obj A ⟶ (Q k).obj B) (P i x) :
    pullProbe f P i x = (inclusion k).map f ≫ x := rfl

lemma pull_clas (f : A ⟶ B) (P : PSh k) (i x) :
    pullProbe ((Q k).map f) P i (clas B P i x) =
      clas A P i ((Cell.pull P f).H i x) := by
  rw [pullProbe_def, inclusion_map]
  exact ((L k).map_comp ((Y).map f) ((B.hoEval P i).symm x)).symm.trans
    (congrArg (L k).map (Cell.hoEval_symm_pre f x))

open Function (Bijective)

lemma clas_aff {P : PSh k} (h : IsAffineLocal P) (a : A.AllAffine) (i) :
    Bijective (clas A P i) := by
  let r := affine_refines k
  refine (r.bijective (thick_aff a) ?_).comp (A.hoEval P i).symm.bijective
  intro B C s w
  refine (C.hoEval P i).bijective.of_comp_iff' _ |>.mp ?_
  simp only [Function.comp_def, Cell.hoEval_pre]
  exact (affine_local_pull h w i).comp (B.hoEval P i).bijective

lemma clas_rep (A B : Cell (SmFT k)) :
    Bijective (fun f : (Q k).obj A ⟶ (Q k).obj B =>
      pullProbe f B.yoneda 0 (clas B _ 0 B.yonedaUnit)) := by
  let u : (inclusion k).obj ((Q k).obj B) ⟶ (proj k 0).obj B.yoneda :=
    clas B _ 0 B.yonedaUnit
  have : IsIso u := by
    change IsIso ((L k).map _)
    have := Cell.hoEval_unit B
    infer_instance
  change Bijective (fun f : (Q k).obj A ⟶ (Q k).obj B => (inclusion k).map f ≫ u)
  refine ⟨fun _ _ e => (inclusion k).map_injective ((cancel_mono _).mp e), fun x => ?_⟩
  obtain ⟨f,e⟩ := (inclusion k).map_surjective (x ≫ inv u)
  exact ⟨f,by simp [e]⟩

def mkSystem (k : Type) [Field k] : System k where
  probe := mkProbe
  pull := pullProbe
  pull_id A P i := AddMonoidHom.ext (fun x => by
    rw [pullProbe_def, (inclusion k).map_id, Category.id_comp]; rfl)
  pull_comp f g P i := AddMonoidHom.ext (fun x => by
    rw [pullProbe_def, Functor.map_comp, Category.assoc]; rfl)
  pull_add f g P i := AddMonoidHom.ext (fun x => by
    rw [pullProbe_def, Functor.map_add, Preadditive.add_comp]; rfl)
  pull_map {_ _} f {_ _} u i x := (Category.assoc ((inclusion k).map f) x ((proj k i).map u)).symm
  cl := clas
  pull_cl := pull_clas
  map_cl A {P _} f i x :=
    ((L k).map_comp ((A.hoEval P i).symm x) (((K k).map f)⟦i⟧')).symm.trans
      (congrArg (L k).map (Cell.hoEval_symm_comp x f))
  represented := clas_rep
  etale {P} h A i :=
    have z : IsZero ((proj k i).obj P) :=
      ((shiftFunctor _ i).map_isZero (zero_π h)).of_iso (projToShift i P)
    ⟨fun _ _ => z.eq_of_tgt ..⟩
  local_bijective {_} h {_} a i := clas_aff h a i
  raw {A P i} x := by
    obtain ⟨B,s,g,w,e⟩ := (refines k).roof (thick_all A) (X := ((K k).obj P)⟦i⟧) x
    obtain ⟨y,rfl⟩ := (B.hoEval P i).symm.surjective g
    refine ⟨B,s,w,y,?_⟩
    rw (transparency := .instances) [pullProbe_def, inclusion_map]
    exact e.symm
  zero {A P i} x h := by
    obtain ⟨B,s,w,e⟩ := ((refines k).eq_iff (thick_all A) ((A.hoEval P i).symm x) 0).mp
      (by rw [Functor.map_zero]; exact h)
    rw [Cell.hoEval_symm_pre, comp_zero, AddEquiv.map_eq_zero_iff] at e
    exact ⟨B,s,w,e⟩

end DA

namespace MixedTate.DAK

public theorem hasSystems : HasSystems := ⟨fun k _ => ⟨DA.mkSystem k⟩⟩

public theorem HasSystems.assemblyStep : HasSystems := hasSystems

end MixedTate.DAK

end OAI.NumberTheory.Transcendence
