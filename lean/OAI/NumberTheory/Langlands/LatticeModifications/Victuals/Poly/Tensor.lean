module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Slot
public import OAI.NumberTheory.Langlands.AG.LinePic

/-!
# Tensoring slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG CategoryTheory Space QC
variable {k : Type} [CommRing k]

variable {A : CommAlgCat.{0} k} {X Y : Space k} {I : Type} [Fintype I]
variable (L : I → Slot X)

def row (x : X A) (e : ∀ i, (L i).Frame x) (j : Σ i, (L i).idx) : A :=
  (L j.1).row x (e j.1) j.2

/-- A product slot of given multidegree. -/
structure Tensor (n : I → ℕ) where
  out : Slot X
  coeff {A : CommAlgCat.{0} k} : ((Σ i, (L i).idx) → A) → out.idx → A
  natural {A B : CommAlgCat.{0} k} u j (f : A ⟶ B) :
    f (coeff u j) = coeff (fun a => f (u a)) j
  scale {A : CommAlgCat.{0} k} u j (r : I → A) :
    coeff (fun a => r a.1 * u a) j = (∏ i, r i ^ n i) * coeff u j
  reads {A : CommAlgCat.{0} k} (x : X A) (e : ∀ i, (L i).Frame x) :
    ∃ d : out.Frame x, out.row x d = coeff (row L x e)
  sees {A : CommAlgCat.{0} k} (hk : IsField A) (x y : X A) :
    out.Match x y → ∀ i, n i ≠ 0 → (L i).Match x y
  cls : out.line.cls = ∑ i, n i • (L i).line.cls

namespace Tensor

def zero : Tensor L 0 where
  out := Slot.one X
  coeff _ _ := 1
  natural _ _ f := map_one f.hom
  scale := by simp
  reads x _ := ⟨Line.Frame.one x, rfl⟩
  sees := by simp
  cls := by change (Line.one X).cls = _; simp

def single [DecidableEq I] (i : I) : Tensor L (Pi.single i 1) where
  out := L i
  coeff u j := u ⟨i, j⟩
  natural _ _ _ := rfl
  scale _ _ _ := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  reads _ e := ⟨e i, rfl⟩
  sees _ x y h j hj := by
    by_cases he : j = i
    · exact he.symm ▸ h
    · simp [he] at hj
  cls := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp

variable {L}

def add {n m} (D : Tensor L n) (E : Tensor L m) : Tensor L (n + m) where
  out := D.out.mul E.out
  coeff u a := D.coeff u a.1 * E.coeff u a.2
  natural u j f := by rw [← D.natural, ← E.natural]; exact map_mul f.hom _ _
  scale u j r := by
    rw [D.scale, E.scale]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm ..
  reads x e := by
    obtain ⟨a, h⟩ := D.reads x e
    obtain ⟨b, k⟩ := E.reads x e
    refine ⟨a.mul b, funext fun j => ?_⟩
    rw [← h, ← k]
    rfl
  sees hk x y h i hi := by
    obtain ⟨d, e⟩ := D.out.peel E.out hk x y h
    by_cases hn : n i = 0
    · exact E.sees hk x y e i (by simpa [hn] using hi)
    · exact D.sees hk x y d i hn
  cls := by
    change (D.out.line.mul E.out.line).cls = _
    simp [D.cls, E.cls, add_smul, Finset.sum_add_distrib]

variable (L)

lemma exists_tensor (n : I → ℕ) : Nonempty (Tensor L n) := by
  classical
  let S : AddSubmonoid (I → ℕ) :=
    { carrier := {n | Nonempty (Tensor L n)}
      zero_mem' := ⟨zero L⟩
      add_mem' := by rintro a b ⟨u⟩ ⟨v⟩; exact ⟨add u v⟩ }
  change n ∈ S
  have e : n = ∑ i, n i • (Pi.single i 1 : I → ℕ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [e]
  exact S.sum_mem fun i _ => S.nsmul_mem (show Pi.single i 1 ∈ S from ⟨single L i⟩) _

end Tensor

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
