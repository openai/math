import OAI.RepresentationTheory.Algebraic.TensorWords

/-!
Slot permutations bring an opposite pair to the front of a mixed tensor word. We specify the
compatible actions on intertwiners.
-/

/-! Word slot permutations and pair extraction. -/

namespace OAI.RepresentationTheory.MixedTensor.Contractions

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Algebraic
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

variable {h : PhaseMode} {x y : Word h}

structure SignedPermutation (x y : Word h) where
  loc : Fin x.n ≃ Fin y.n
  sign a : y.sign (loc a) = x.sign a

def SignedPermutation.back (r : SignedPermutation x y) : y.cols ≃ x.cols where
  toFun i := i ∘ r.loc
  invFun j := j ∘ r.loc.symm
  left_inv i := funext fun _ => congrArg i (r.loc.apply_symm_apply _)
  right_inv j := funext fun _ => congrArg j (r.loc.symm_apply_apply _)

def SignedPermutation.perm (r : SignedPermutation x y) : RepHom x y :=
  Matrix.of fun i j => if r.back i = j then 1 else 0

theorem SignedPermutation.perm_apply (r : SignedPermutation x y) (i : y.cols) (j : x.cols) :
    r.perm i j = if i ∘ r.loc = j then 1 else 0 := rfl

theorem SignedPermutation.perm_mul (r : SignedPermutation x y) {α : Type*} (u : Matrix x.cols α ℂ)
    (i : y.cols) (j : α) :
    (r.perm * u) i j = u (i ∘ r.loc) j := by
  simp [Matrix.mul_apply, perm_apply]

theorem SignedPermutation.intertwines_perm (r : SignedPermutation x y) : Intertwines x y r.perm := by
  intro g
  ext i j
  obtain ⟨j, rfl⟩ := r.back.surjective j
  rw [r.perm_mul, Matrix.mul_apply]
  simp only [SignedPermutation.perm, Matrix.of_apply, r.back.injective.eq_iff,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [act_eq_kron, act_eq_kron, kron_apply, kron_apply]
  exact Fintype.prod_equiv r.loc _ _ (fun a => by rw [r.sign];rfl)

theorem SignedPermutation.length (r : SignedPermutation x y) : x.n = y.n :=
  by simpa using Fintype.card_congr r.loc

def oppositePair : Word .lifted :=
  ⟨_, fun _ => Word.pair_weight_zero true⟩

abbrev firstPair (n : ℕ) : Fin 2 → Fin (2+n) := Fin.castAdd n

private theorem exists_perm_pair {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    ∃ m, ∃ e : Fin n ≃ Fin (2+m),
      e a = firstPair m 0 ∧ e b = firstPair m 1 := by
  have : 2 ≤ n := by
    have e : a.val ≠ b.val := fun E => h (Fin.ext E)
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le this
  let s := Equiv.swap a (firstPair m 0)
  refine ⟨m, s.trans (Equiv.swap (s b) (firstPair m 1)), ?_, Equiv.swap_apply_left ..⟩
  have sa : s a = firstPair m 0 := Equiv.swap_apply_left ..
  have nb : s a ≠ s b := s.injective.ne h
  have n1 : s a ≠ firstPair m 1 := by
    rw [sa]
    intro e
    have : (0 : ℕ) = 1 := congrArg Fin.val e
    contradiction
  exact (Equiv.swap_apply_of_ne_of_ne nb n1).trans sa

theorem oppositePair_cut (x : Word .lifted) (a b : Fin x.n)
    (ha : x.sign a = true) (hb : x.sign b = false) :
    ∃ y : Word .lifted, ∃ r : SignedPermutation x (oppositePair.append y),
      r.loc a = firstPair y.n 0 ∧ r.loc b = firstPair y.n 1 := by
  obtain ⟨m, e, ea, eb⟩ := exists_perm_pair a b (by rintro rfl; simp [ha] at hb)
  let y : Signs := ⟨m, fun j => x.sign (e.symm (Fin.natAdd 2 j))⟩
  have key (i : Fin (2+m)) :
      Fin.append oppositePair.sign y.sign i = x.sign (e.symm i) := by
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      fin_cases i
      · change true = x.sign (e.symm (firstPair m 0))
        rw [← ea, e.symm_apply_apply, ha]
      · change false = x.sign (e.symm (firstPair m 1))
        rw [← eb, e.symm_apply_apply, hb]
    | right j => exact Fin.append_right oppositePair.sign y.sign j
  have yw : y.weight = 0 := by
    have w : (oppositePair.toSigns.append y).weight = x.weight :=
      Fintype.sum_equiv e.symm _ _ (fun i => congrArg chargeSign (key i))
    rwa [Signs.weight_append, oppositePair.balanced rfl, x.balanced rfl, zero_add] at w
  exact ⟨⟨y, fun _ => yw⟩,
    ⟨e, fun i => (key (e i)).trans (congrArg _ (e.symm_apply_apply i))⟩,
    ea, eb⟩

abbrev constantColumn (k : BasisIndex) : oppositePair.cols := fun _ => k

variable {x₀ y₀ : Word .lifted} {a b : Fin x₀.n}

theorem SignedPermutation.oppositePair_cols (r : SignedPermutation x₀ (oppositePair.append y₀))
    (ha : r.loc a = firstPair y₀.n 0) (hb : r.loc b = firstPair y₀.n 1)
    (i j : x₀.cols) (ia : i a = 1) (ib : i b = 1)
    (ja : j a = 0) (jb : j b = 0)
    (e : ∀ c, c ≠ a → c ≠ b → j c = i c) :
    ∃ k : y₀.cols,
      i = Fin.append (constantColumn 1) k ∘ r.loc ∧
      j = Fin.append (constantColumn 0) k ∘ r.loc := by
  obtain ⟨⟨w, k⟩, ew⟩ := (appendEquiv oppositePair y₀).surjective (r.back.symm i)
  have ei : i = Fin.append w k ∘ r.loc :=
    (r.back.apply_symm_apply i).symm.trans (congrArg r.back ew.symm)
  rw [ei, Function.comp_apply, ha] at ia
  rw [ei, Function.comp_apply, hb] at ib
  have hw : w = constantColumn 1 := by
    funext z
    change Fin 2 at z
    fin_cases z
    · exact (Fin.append_left w k (0 : Fin 2)).symm.trans ia
    · exact (Fin.append_left w k (1 : Fin 2)).symm.trans ib
  subst w
  refine ⟨k, ei, ?_⟩
  funext c
  by_cases ca : c = a
  · rw [ca, ja, Function.comp_apply, ha]
    exact (Fin.append_left (constantColumn 0) k (0 : Fin 2)).symm
  by_cases cb : c = b
  · rw [cb, jb, Function.comp_apply, hb]
    exact (Fin.append_left (constantColumn 0) k (1 : Fin 2)).symm
  rw [e c ca cb, ei, Function.comp_apply, Function.comp_apply]
  have zza := r.loc.injective.ne ca
  have zzb := r.loc.injective.ne cb
  rw [ha] at zza; rw [hb] at zzb
  generalize r.loc c = z at *
  change Fin (oppositePair.n + y₀.n) at z
  induction z using Fin.addCases with
  | left z =>
    change Fin 2 at z
    fin_cases z
    · exact (zza rfl).elim
    · exact (zzb rfl).elim
  | right z => rw [Fin.append_right,Fin.append_right]

end

end OAI.RepresentationTheory.MixedTensor.Contractions

namespace OAI.RepresentationTheory.MixedTensor.Contractions

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Algebraic
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

variable {x y z s t : Word .lifted}

theorem intertwines_smul (c : ℂ) {u : RepHom x y}
    (hu : Intertwines x y u) : Intertwines x y (c • u) := by
  intro g
  rw [Matrix.smul_mul, Matrix.mul_smul, hu]

theorem intertwines_one (x : Word .lifted) : Intertwines x x 1 := by
  intro g
  rw [Matrix.one_mul, Matrix.mul_one]

theorem intertwines_mul {u : RepHom y z} {v : RepHom x y}
    (hu : Intertwines y z u) (hv : Intertwines x y v) :
    Intertwines x z (u * v) := by
  intro g
  rw [Matrix.mul_assoc, hv, ← Matrix.mul_assoc, hu, Matrix.mul_assoc]

theorem intertwines_box {u : RepHom x y} {v : RepHom s t}
    (hu : Intertwines x y u) (hv : Intertwines s t v) :
    Intertwines _ _ (wordReindexedKron u v) := by
  intro g
  rw [act_cat, act_cat, wordReindexedKron, reindexedKron_mul, reindexedKron_mul, hu, hv]

structure TensorAutomorphism where
  transform {x y : Word .lifted} (u : RepHom x y) (hu : Intertwines x y u) : RepHom x y
  intertwines_transform {x y : Word .lifted} (u : RepHom x y) (hu : Intertwines x y u) :
    Intertwines x y (transform u hu)
  smul {x y : Word .lifted} (u : RepHom x y) (hu : Intertwines x y u) (c : ℂ) :
    transform _ (intertwines_smul c hu) = c • transform u hu
  one (x : Word .lifted) : transform _ (intertwines_one x) = 1
  mul {x y z : Word .lifted} (u : RepHom y z) (v : RepHom x y)
    (hu : Intertwines y z u) (hv : Intertwines x y v) :
    transform _ (intertwines_mul hu hv) = transform u hu * transform v hv
  box {x y s t : Word .lifted} (u : RepHom x y) (v : RepHom s t)
    (hu : Intertwines x y u) (hv : Intertwines s t v) :
    transform _ (intertwines_box hu hv) = wordReindexedKron (transform u hu) (transform v hv)
  perm {x y : Word .lifted} (r : SignedPermutation x y) : transform _ r.intertwines_perm = r.perm

def contragredient (g : GL₂) : GL₂ where
  val := g.inv.transpose
  inv := g.val.transpose
  val_inv := by rw [← Matrix.transpose_mul,g.val_inv,Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul,g.inv_val,Matrix.transpose_one]

theorem contragredient_invol (g : GL₂) :
    contragredient (contragredient g) = g := rfl

theorem act_contragredient (x : Word .lifted) (g : GL₂) :
    act x (contragredient g) = act (dual x) g := by
  ext i j
  rw [act_eq_kron, act_eq_kron, kron_apply, kron_apply]
  apply Finset.prod_congr rfl
  intro a _
  change letter (x.sign a) _ _ _ = letter (!(x.sign a)) _ _ _
  cases x.sign a <;> rfl

theorem intertwines_dual_iff (x y : Word .lifted) (u : RepHom x y) :
    Intertwines (dual x) (dual y) u ↔ Intertwines x y u := by
  unfold Intertwines
  simp only [← act_contragredient]
  symm
  exact (Function.Involutive.surjective contragredient_invol).forall

theorem TensorAutomorphism.intertwines_transform_dual (r : TensorAutomorphism) (u : RepHom x y)
    (hu : Intertwines x y u) :
    Intertwines (dual x) (dual y) (r.transform (x := x) (y := y) u hu) :=
  (intertwines_dual_iff x y _).mpr (r.intertwines_transform u hu)

def TensorAutomorphism.Involutive (r : TensorAutomorphism) : Prop :=
  ∀ {x y : Word .lifted} (u : RepHom x y) (hu : Intertwines x y u),
    r.transform _ (r.intertwines_transform_dual u hu) = u

end

end OAI.RepresentationTheory.MixedTensor.Contractions
