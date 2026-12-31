module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Screen
public import OAI.NumberTheory.Langlands.AG.QC.Sec.FunctionLocus
import OAI.NumberTheory.Langlands.AG.QC.Line.Mul
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# The unit-determinant window of the root projective space
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

open AG Function
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {d : ℕ}
variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
open _root_.CategoryTheory Space _root_.OAI.NumberTheory.Langlands.Witt Witness
local notation "CC" => CommAlgCat.of k
variable {X Y : Space k}

open ProjSpace QC
local notation "I" => Index n d
local notation "P" => ProjSpace X I
local notation "O" => O1 X I
local notation "o" => (none : Index n d)
local notation "U" => ProjSpace.Chart X o
local notation "j₀" => chart X o
variable (F : Family p n d X Y)
variable (s : Seed p n d k)
variable {A : CommAlgCat.{0} k}
variable {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

section
omit [ZeroCast k p] [PerfectRing k p]

def dots (x : U A) : I → A := coords (ProjSpace.Chart.frame x)

lemma dots_o (x : U A) : dots x o = 1 := ProjSpace.Chart.coeff_frame_self x

lemma dots_other (x : U A) (i : Fin n × Fin d) :
    dots x (some i) = x.2 ⟨some i,by simp⟩ := ProjSpace.Chart.coeff_frame_ne x _

lemma dots_map (x : U A) {B} (φ : A ⟶ B) :
    dots ((U).map φ x) = fun i => φ (dots x i) := by
  funext i
  cases i with
  | none => rw [dots_o,dots_o]; exact φ.hom.map_one.symm
  | some => rw [dots_other,dots_other]; rfl

def probe (x : U A) : Mat p n A := step s _ (dots x)

lemma probe_map (x : U A) {B} (φ : A ⟶ B) :
    probe s ((U).map φ x) = mm φ.hom.toRingHom (probe s x) := by
  rw [probe,probe,dots_map,mm_step]

def level : (unit U).Sec where
  eval x := (probe s x).det.coeff d
  naturality φ x := by subst_vars; rw [probe_map,coeff_mm]; rfl

def window : Set (P).Pt := ptMap j₀ '' (level s).nonvanishing

lemma open_window : IsOpen (window (X := X) s) :=
  (openImm_chart _ _).isOpenMap _ ((level s).isOpen_nonvanishing (Line.one _).isLine.isBundle)

omit [ZeroCast K p] [PerfectRing K p]

lemma mem_window (x : U (CC K)) :
    point ((j₀).app x) ⊥ ∈ window s ↔ (probe s x).det.coeff d ≠ 0 := by
  rw [← ptMap_point,window]
  rw [← Set.mem_preimage,Set.preimage_image_eq _ (openImm_chart ..).injective]
  exact (level s).point_mem_nonvanishing_function x ⊥

lemma within (x : P (CC K)) (e : (O).Frame x) (h : point x ⊥ ∈ window s) :
    coords e o ≠ 0 := by
  have hx : point x ⊥ ∈ Set.range (ptMap j₀) := Set.image_subset_range _ _ h
  rw [range_ptMap_chart,Sec.point_mem_nonvanishing_frame _ e] at hx; exact hx

end

/-- Good base point: no solutions outside the window in its fiber. -/
def clearSky (S : Set (P).Pt) : Set X.Pt :=
  (ptMap (π _ _) '' (S \ window s))ᶜ

omit [ZeroCast k p] [PerfectRing k p] in
lemma clear_mem {S : Set (P).Pt} {x : (P).Pt} (h : x ∈ S)
    (hs : ptMap (π _ _) x ∈ clearSky s S) : x ∈ window s := by
  by_contra ne
  exact hs ⟨_,⟨h,ne⟩,rfl⟩

variable {F s} {S : Set (ProjSpace X (Index n d)).Pt}

lemma window_solution (hs : Screen F s S) (y : Y (CC K))
    (x : U (CC K)) (e : F.f.app y = x.1) :
    point ((j₀).app x) ⊥ ∈ S ↔ ∀ i, In (seen F y) ((probe s x).col i) :=
  hs.2 y ((j₀).app x) e (ProjSpace.Chart.frame x)

omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] [ZeroCast K p] [PerfectRing K p] in
private lemma spans_of_ne {v : I → CC K} (i) (h : v i ≠ 0) :
    Ideal.span (Set.range v) = ⊤ := by
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i))
    (isUnit_iff_ne_zero.mpr h)

lemma clear_good (hs : Screen F s S) (y : Y (CC K)) (i : Fin n)
    (hy : point (F.f.app y) ⊥ ∈ clearSky s S) :
    Witness.Good (seen F y) (testVec s _) := by
  intro z hz
  funext j
  change z j = 0
  by_contra ne
  let v : I → CC K := fun t => Option.elim t 0 (fun c => z c.2)
  obtain ⟨x,e,b,w⟩ := exists_coords (F.f.app y) v (spans_of_ne (some (i,j)) ne)
  have xp : ptMap (π _ _) (point x ⊥) ∈ clearSky s S := by rw [ptMap_point]; rwa [← b] at hy
  have sol : point x ⊥ ∈ S := by
    rw [hs.2 y x b.symm e,w]
    intro i
    rw [col_step,show v o = 0 from rfl,WittVector.teichmuller_zero,zero_smul,zero_sub]
    -- hz gives this after negation
    have neg (z : Vec p n (CC K)) :
        algebraMap _ (Ghost p (CC K)) ∘ (-z) = -(algebraMap _ _ ∘ z) :=
      funext fun _ => map_neg ..
    rw [In, neg]
    exact Submodule.neg_mem _ hz
  exact within s x e (clear_mem s sol xp) (by rw [w]; rfl)

lemma clear_sol [Witness.API p] [IsAlgClosed K]
    (hs : Screen F s S) (y : Y (CC K))
    (hy : point (F.f.app y) ⊥ ∈ clearSky s S) :
    ∃ x : U (CC K), x.1 = F.f.app y ∧ point ((j₀).app x) ⊥ ∈ S := by
  choose z h using fun i => Witness.API.root (seen F y) (F.box.below y)
    (F.box.colength K y) (clear_good hs y i hy) ((orig s _).col i)
  let val : I → CC K := fun c => c.elim 1 (fun ij => z ij.1 ij.2)
  let x : U (CC K) := ⟨F.f.app y, fun i => val i.1⟩
  refine ⟨x,rfl,(window_solution hs y x rfl).mpr (fun i => ?_)⟩
  rw [probe,col_step,dots_o,map_one,one_smul]
  simp only [dots_other]
  exact h i

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
