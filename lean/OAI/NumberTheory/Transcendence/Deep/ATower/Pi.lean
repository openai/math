module

public import OAI.NumberTheory.Transcendence.Deep.ATower.Base

/-!
# Products & exactness of tower limits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.ATower

universe u v

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type u} (A : ι → ATower.{v} p)

abbrev pi : ATower p where
  X n := ∀ i, A i n
  kill n x := funext fun i => (A i).kill n (x i)
  map h :=
    { toFun := fun x i => (A i).map h (x i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  map_self _ := funext fun i => (A i).map_self _
  map_map _ _ _ := funext fun i => (A i).map_map ..

@[simp] lemma pi_map_apply {m n : ℕ} (h : m ≤ n) (x : pi A n) (i : ι) :
    (pi A).map h x i = (A i).map h (x i) := rfl

def eval (i : ι) : (pi A).Hom (A i) where
  f _ := Pi.evalAddMonoidHom _ i
  comm _ _ := rfl

@[simp] lemma eval_f (i : ι) (n : ℕ) (x : pi A n) :
    (eval A i).f n x = x i := rfl

variable {A} {B : ATower p}

def Hom.pi (f : ∀ i, B.Hom (A i)) : B.Hom (ATower.pi A) where
  f n := AddMonoidHom.pi fun i => (f i).f n
  comm _ _ := funext fun i => (f i).comm _ _

@[simp] lemma Hom.pi_f (f : ∀ i, B.Hom (A i)) (n : ℕ) (x : B n) (i : ι) :
    (Hom.pi f).f n x i = (f i).f n x := rfl

@[simp] lemma Hom.eval_comp_pi (f : ∀ i, B.Hom (A i)) (i : ι) :
    (eval A i).comp (Hom.pi f) = f i := rfl

variable (A)

def piLim : (pi A).Lim ≃ₗ[ℤ_[p]] (∀ i, (A i).Lim) where
  __ := LinearMap.pi (fun i => (eval A i).lim)
  invFun y :=
    { val := fun n i => y i n
      compat := fun h => funext fun i => (y i).compat h }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma piLim_apply (x : (pi A).Lim) (i : ι) :
    piLim A x i = (eval A i).lim x := rfl

@[simp] lemma piLim_symm_apply (y : ∀ i, (A i).Lim) (n : ℕ) (i : ι) :
    (piLim A).symm y n i = y i n := rfl

open Function

lemma Lim.exists_of_surj (P : ∀ n, B n → Prop) (h : ∃ x, P 0 x)
    (hs : ∀ n x, P n x → ∃ y, P (n+1) y ∧ B.map (Nat.le_succ n) y = x) :
    ∃ x : B.Lim, ∀ n, P n (x n) := by
  obtain ⟨x,hx⟩ := h
  choose f hf ef using hs
  let y : ∀ n, { y // P n y } := Nat.rec ⟨x,hx⟩ fun n z => ⟨f n z.val z.prop, hf ..⟩
  refine ⟨⟨fun n => (y n).val, fun {m n} h => ?_⟩, fun n => (y n).prop⟩
  induction n, h using Nat.le_induction with
  | base => exact B.map_self _
  | succ n h ih =>
    have he : B.map (Nat.le_succ n) (y (n+1)).val = (y n).val := ef ..
    rw [← B.map_map h (Nat.le_succ n), he, ih]

namespace Hom

variable {C D E : ATower p}

def KerSurj (f : B.Hom C) : Prop :=
  ∀ n x, f.f n x = 0 → ∃ y, f.f (n+1) y = 0 ∧ B.map (Nat.le_succ n) y = x

lemma kerSurj_of_exact (a : E.Hom B) (f : B.Hom C)
    (h : ∀ n, Function.Exact (a.f n) (f.f n))
    (hE : ∀ n, Surjective (E.map (Nat.le_succ n))) :
    f.KerSurj := by
  intro n x hx
  obtain ⟨x,rfl⟩ := (h n x).mp hx
  obtain ⟨y,rfl⟩ := hE n x
  exact ⟨a.f _ y, (h _ _).mpr ⟨_,rfl⟩, a.comm _ _⟩

lemma exists_lim_of_kerSurj (f : B.Hom C) (h : f.KerSurj)
    (x : C.Lim) (hx : ∀ n, ∃ y, f.f n y = x n) :
    ∃ y, f.lim y = x := by
  obtain ⟨y,hy⟩ := Lim.exists_of_surj (fun n y => f.f n y = x n) (hx 0)
    (fun n z hz => by
      obtain ⟨y,hy⟩ := hx (n+1)
      obtain ⟨e,he,he'⟩ := h n (z - B.map (Nat.le_succ n) y)
        (by rw [map_sub, hz, ← f.comm, hy, x.compat, sub_self])
      exact ⟨e+y, by rw [map_add, he, hy, zero_add], by rw [map_add, he', sub_add_cancel]⟩)
  exact ⟨y, Lim.ext hy⟩

lemma lim_exact_of_kerSurj (f : B.Hom C) (g : C.Hom D)
    (h : ∀ n, Function.Exact (f.f n) (g.f n)) (hf : f.KerSurj) :
    Function.Exact f.lim g.lim := by
  intro x
  constructor
  · exact fun hx => f.exists_lim_of_kerSurj hf x fun n =>
      (h n _).mp (congrArg (fun y : D.Lim => y n) hx)
  · rintro ⟨y,rfl⟩
    exact Lim.ext fun n => (h n _).mpr ⟨y n,rfl⟩

end Hom

end OAI.NumberTheory.Transcendence.Deep.ATower
