module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.AffDescent
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Coeff
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
import OAI.NumberTheory.Langlands.AG.QIdeal.Ops
import OAI.NumberTheory.Langlands.AG.QC.Sec.Scale
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Sections along a closed cone
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG _root_.CategoryTheory Space QC
variable {k : Type} [CommRing k]

variable {A B : CommAlgCat.{0} k} {ι : Type} {X Y : Space k}
variable {L : Line X} (f : X ⟶ Y) (t : ι → L.sheaf.Sec)

def Parallel (x : X B) (c : ι → B) : Prop :=
  ∀ i j, c i • (t j).eval x = c j • (t i).eval x

def Separates : Prop :=
  ∀ {K : CommAlgCat.{0} k}, IsField K → ∀ x y : X K,
    f.app x = f.app y → ∀ c : ι → K,
      c ≠ 0 → Parallel t x c → Parallel t y c → x = y

def coord (x : X B) (s : (unit Y).Sec) : B := s.eval (f.app x)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] in
private lemma locus (c : ι → (unit X).Sec) :
    ∃ Z : Subsp X, ClosedImm Z.ι ∧ ∀ {B} (x : X B),
      Z.mem x ↔ Parallel t x (fun i => (c i).eval x) := by
  let eqn := fun i j => (t j).map ((c i).scaleEnd _) - (t i).map ((c j).scaleEnd _)
  let I : QIdeal X := ⨆ i, ⨆ j, (QIdeal.Stamp.ofSec L (eqn i j)).ideal
  refine ⟨_, I.closedImm_zeros, ?_⟩
  intro B x
  simp only [I, QIdeal.mem_zeros, QIdeal.val_iSup, iSup_eq_bot, QIdeal.Stamp.val_ofSec_bot]
  exact forall₂_congr fun _ _ => sub_eq_zero

theorem cone [ProperDescent k] (hy : IsAffine Y) (h : UniversallyClosed f)
    (gen : Generates t) (sep : Separates f t)
    (s : L.sheaf.Sec) (v : ι → (unit Y).Sec) :
    ∃ n : ℕ, ∃ a : (unit Y).Sec, ∀ {K : CommAlgCat.{0} k}, IsField K →
      ∀ (x : X K) (e : L.Frame x) (r : K),
        (∀ i, coord f x (v i) = r * e.coeff ((t i).eval x)) →
        coord f x a = (r * e.coeff (s.eval x)) ^ (p ^ n) := by
  let c (i) := (v i).pull f
  obtain ⟨Z, cl, mem⟩ := locus t c
  obtain ⟨z, ze⟩ := realize (L := L.pull Z.ι) (t := fun i => (t i).pull Z.ι)
    (gen.pull Z.ι) (fun i => (c i).pull Z.ι)
    (fun x => (mem x.1).mp x.2) (s.pull Z.ι)
  have fiber {K : CommAlgCat.{0} k} (hk : IsField K) (x y : Z.space K)
      (e : f.app x.1 = f.app y.1) : (z.eval x : K) = z.eval y := by
    have ex : coord f x.1 = coord f y.1 := by unfold coord; rw [e]
    have van (p : Z.space K) (h : coord f p.1 ∘ v = 0) : (z.eval p : K) = 0 := by
      refine scalar_unique gen p.1 ?_
      intro i
      refine (ze p i).trans ?_
      change coord f p.1 (v i) • s.eval p.1 = _
      rw [show coord f p.1 (v i) = 0 from congr_fun h i, zero_smul, zero_smul]
    by_cases d : coord f x.1 ∘ v = 0
    · exact (van x d).trans (van y (ex ▸ d)).symm
    have q : x = y := Subtype.ext
      (sep hk x.1 y.1 e _ d ((mem _).mp x.2) (by rw [ex]; exact (mem _).mp y.2))
    subst y
    rfl
  obtain ⟨n, a, ha⟩ := descend p (Z.ι ≫ f) hy (cl.universallyClosed.comp h) z fiber
  refine ⟨n, a, ?_⟩
  intro K hk x e r he
  have swap (b b' : L.sheaf.obj x) :
      (r * e.coeff b) • b' = (r * e.coeff b') • b := by
    apply e.coeff_injective
    rw [e.coeff_smul, e.coeff_smul, mul_right_comm]
  let y : Z.space K := ⟨x, (mem _).mpr (by
      intro i j
      change coord f x (v i) • _ = coord f x (v j) • _
      rw [he, he, swap])⟩
  have ey : (z.eval y : K) = r * e.coeff (s.eval x) := by
    refine scalar_unique gen x ?_
    intro i
    refine (ze y i).trans ?_
    change coord f x (v i) • s.eval x = _
    rw [he, swap]
  rw [← ey]
  exact ha hk y

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
