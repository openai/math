module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.Basic
public import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-! # Package additional legs; products; direct sums -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

variable {X A B α β ι : Type}

namespace SFormat

def zero (a : Format X α) : SFormat X α := ⟨a,fun _ => 0,.const 0⟩
@[simp] theorem zero_fmt (a : Format X α) : (zero a).fmt = a := rfl
@[simp] theorem zero_score (a : Format X α) (i) : (zero a).score i = 0 := rfl

def diag (s : Finset X) (hs : s.Nonempty) (σ : α → ℝ) : SFormat X α :=
  ⟨.diag s hs, σ, .diag ..⟩
@[simp] theorem diag_fmt (s : Finset X) hs (σ : α → ℝ) :
    (diag s hs σ).fmt = .diag s hs := rfl
@[simp] theorem diag_score (s : Finset X) hs (σ : α → ℝ) :
    (diag s hs σ).score = σ := rfl

variable {α : ι → Type}

def pi [Finite ι] (a : ∀ i, SFormat X (α i)) : SFormat X (∀ i, α i) :=
  ⟨.pi fun i => (a i).fmt, fun j => ∑ᶠ i, (a i).score (j i), .pi fun i => (a i).valid⟩
@[simp] theorem pi_fmt [Finite ι] (a : ∀ i, SFormat X (α i)) :
    (pi a).fmt = .pi fun i => (a i).fmt := rfl
@[simp] theorem pi_score [Finite ι] (a : ∀ i, SFormat X (α i)) (j) :
    (pi a).score j = ∑ᶠ i, (a i).score (j i) := rfl

def direct (s : Finset X) (hs : s.Nonempty) (a : ∀ i, SFormat X (α i))
    (ha : ∀ i, (a i).fmt.On s) : SFormat X (Σ i, α i) :=
  ⟨.direct s hs (fun i => (a i).fmt) ha, fun j => (a j.1).score j.2,
    .direct s hs ha (fun i => (a i).valid)⟩
@[simp] theorem direct_fmt (s : Finset X) hs (a : ∀ i, SFormat X (α i)) ha :
    (direct s hs a ha).fmt = .direct s hs (fun i => (a i).fmt) ha := rfl
@[simp] theorem direct_score (s : Finset X) hs (a : ∀ i, SFormat X (α i)) ha (j) :
    (direct s hs a ha).score j = (a j.1).score j.2 := rfl

end SFormat
namespace Sheet

/-- Convert a sheet of vectors into a sheet of entries, using specified additional legs. -/
def packScore [Countable ι] (x : Sheet X (ι → A)) (I : SFormat X ι) : Sheet X A :=
  x.zipWith (mk I id) fun v i => v i
def pack [Countable ι] (x : Sheet X (ι → A)) (I : Format X ι) : Sheet X A :=
  x.packScore (.zero I)

@[simp] theorem packScore_mk [Countable ι] [Countable α]
    (a : SFormat X α) (v : α → ι → A) (I : SFormat X ι) :
    (mk a v).packScore I = mk (a.prod I) (fun ij => v ij.1 ij.2) :=
  zipWith_mk ..

@[simp] theorem pack_mk [Countable ι] [Countable α]
    (a : SFormat X α) (v : α → ι → A) (I : Format X ι) :
    (mk a v).pack I = mk (a.prod (.zero I)) (fun ij => v ij.1 ij.2) :=
  packScore_mk ..

section Pi

variable [Finite ι] {A : ι → Type}

def pi (x : ∀ i, Sheet X (A i)) : Sheet X (∀ i, A i) :=
  mk (.pi fun i => (x i).shape) fun j i => (x i).val (j i)

@[simp] theorem pi_mk {α : ι → Type} [∀ i, Countable (α i)]
    (a : ∀ i, SFormat X (α i)) (v : ∀ i, α i → A i) :
    pi (fun i => mk (a i) (v i)) = mk (.pi a) (fun j i => v i (j i)) := by
  choose e h using fun i => rel (s := a i) (v := v i) rfl
  refine reindex (.piCongrRight e) ?_ ?_ ?_
  · intro x j k
    exact forall_congr' fun i => (h i).fmt x (j i) (k i)
  · intro j
    exact finsum_congr fun i => (h i).score (j i)
  · intro j
    funext i
    exact (h i).val (j i)

end Pi

section Direct

variable [Countable ι]

def direct (s : Finset X) (hs : s.Nonempty) (x : ι → Sheet X A)
    (hx : ∀ i, (x i).support ⊆ s) : Sheet X A :=
  mk (.direct s hs (fun i => (x i).shape) (fun i => Format.on_iff.mpr (hx i)))
    fun j => (x j.1).val j.2


theorem support_direct (s : Finset X) hs (x : ι → Sheet X A) hx :
    (direct s hs x hx).support ⊆ s := by
  rw [direct, support_mk, SFormat.direct_fmt]
  exact Format.on_iff.mp (Format.on_direct ..)

@[simp] theorem direct_mk {α : ι → Type} [∀ i, Countable (α i)]
    (s : Finset X) hs (a : ∀ i, SFormat X (α i)) (v : ∀ i, α i → A) ha :
    direct s hs (fun i => mk (a i) (v i)) ha =
      mk (.direct s hs a (fun i => Format.on_iff.mpr (by simpa only [support_mk] using ha i)))
        (fun j => v j.1 j.2) := by
  choose e h using fun i => rel (s := a i) (v := v i) rfl
  refine reindex (.sigmaCongrRight e)
    ?_ (fun j => (h j.1).score j.2) (fun j => (h j.1).val j.2)
  rintro x ⟨i,j⟩ ⟨k,l⟩
  by_cases hik : i = k
  · subst k
    simp only [SFormat.direct_fmt, Equiv.sigmaCongrRight_apply, Format.direct_eqAt_same]
    exact (h i).fmt ..
  · simp only [SFormat.direct_fmt]
    constructor <;> intro hj hx <;>
      exact (hik (Format.direct_eqAt_tag _ _ _ _ x _ _ hx hj)).elim

end Direct
end Sheet
end OAI.NumberTheory.Langlands.Tensor
