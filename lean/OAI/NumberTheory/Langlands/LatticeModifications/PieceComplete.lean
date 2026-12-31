module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arbor
import OAI.NumberTheory.Langlands.LatticeModifications.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Pullback

/-! Completeness of the tower of markers. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {a : ℕ}
  {X : Space k} {A : CommAlgCat.{0} k}
variable {t u l m : ℕ∞} {B : CommAlgCat.{0} k}


variable {s : ℕ → ℕ∞} (mono : Monotone s) (high : ∀ m : ℕ, (m : ℕ∞) < s m)
include mono high

namespace oak
open isoJet

lemma complete_fits (c : isoJet p k n E ⊤ A)
    (j : ∀ m, isoJet p k n E (s m) A)
    (f : ∀ m, Fits σ a c (j m))
    (h : ∀ m, (lower (mono m.le_succ)).app (j (m+1)) = j m) :
    ∃ y, Fits (t := ⊤) σ a c y ∧ ∀ m, (lower le_top).app y = j m := by
  obtain ⟨y,hy⟩ := isoJet.complete mono high j h (f 0).std
  have g (m) := f m
  simp only [← hy] at g
  have st := (g 0).std
  have b := (g 0).bound
  rw [src_lower_app] at st
  rw [tgt_lower_app] at b
  refine ⟨y, ⟨st,b,⟨a,b,le_top⟩,separated high ?_ ?_⟩,hy⟩
  · exact (congrArg (·.app y) (F_src 1 σ)).trans (by rw [Space.comp_app,st,latSpace.F_std])

  · intro m
    let c' := (lower le_rfl).app c
    have e : c' = c := by simp [c']
    have f' : Fits σ a c' ((lower (le_top (a := s m))).app y) := by rw [e]; exact g m
    erw [← Space.comp_app,F_lower,Space.comp_app,lower_castAfter _ _ _ _ _ f'.room]
    exact f'.twist

end oak

namespace uBranch

open Langlands

variable {w : List (Step n E)}
variable (r : ∀ m, MarkRange w a (s m) ⊤)
include r

omit mono in
lemma separated {x y : piece p k σ w a ⊤ ⊤ A}
    (h : ∀ m, (lowerOver _ (le_top (a := s m)) le_rfl).app x =
      (lowerOver _ le_top le_rfl).app y) : x = y := by
  let rt : MarkRange w a ⊤ ⊤ := .top
  apply (piece_trim_pb p k σ rt (r 0) le_top).app_ext _ (h 0)
  let q := root p k σ rt
  have e m := congrArg (root p k σ (r m)).app (h m)
  apply Subtype.ext
  apply Prod.ext
  · -- trim along key
    have eq := e 0
    rw [← Space.comp_app,← Space.comp_app,(piece_trim_pb _ _ _ rt _ _).w.symm] at eq
    exact congrArg (fun z => z.val.1) eq
  · exact isoJet.separated high (oak.fits (q.app x)).std
      (fun m => congrArg (fun z => z.val.2) (e m))


lemma complete (v : uAtlas p k σ w ⊤ A)
    (d : ∀ m, piece p k σ w a (s m) ⊤ A)
    (g : ∀ m, (project ..).app (d m) = v)
    (h : ∀ m, (lowerOver _ (mono m.le_succ) le_rfl).app (d (m+1)) = d m) :
    ∃ y : piece p k σ w a ⊤ ⊤ A, (project ..).app y = v ∧
      ∀ m, (lowerOver _ le_top le_rfl).app y = d m := by
  let rt : MarkRange w a ⊤ ⊤ := .top
  let q (m) := (root p k σ (r m)).app (d m)
  have e (m) : (q m).val.1 = v.clutch := congrArg (·.clutch) (g m)
  obtain ⟨j,f,hj⟩ := oak.complete_fits mono high (σ := σ) (a := a) v.clutch (fun m => (q m).val.2)
    (fun m => by rw [← e m]; exact (q m).property) (fun m =>
      congrArg (fun x => ((root p k σ (r m)).app x).val.2) (h m))
  obtain ⟨y,hy,g'⟩ := (root_pb p k σ rt).exists_app ⟨(_,j),f⟩ v rfl
  refine ⟨y,g',fun m => (root_pb p k σ (r m)).app_ext ?_ ?_⟩
  · rw [← comp_app, (piece_trim_pb _ _ _ rt _ _).w.symm,comp_app,hy]
    exact Subtype.ext (Prod.ext (e m).symm (hj m))
  · rw [← comp_app,lowerOver_project,returnLeg.lower_refl,Category.comp_id,g,g']

end uBranch
end OAI.NumberTheory.Langlands.LatticeModifications
