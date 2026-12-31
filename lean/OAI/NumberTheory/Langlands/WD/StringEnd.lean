module

public import OAI.NumberTheory.Langlands.StringHom
public import OAI.NumberTheory.Langlands.WD.EndOp

/-!
# Endpoints of a string
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open Function

variable (X Y : FRep k W) (hx : X.OpenKer) (m : ℕ)

def coinvString : (string X hx m).coinv.Equiv X := by
  apply coinvEquiv _ (projHead X hx m)
  · intro x
    exact ⟨gen X hx m 0 x, by rw [projHead_apply, gen_apply, Fin.val_zero, ite_eq_left rfl]⟩
  · intro y
    change y 0 = 0 ↔ y ∈ LinearMap.range (string X hx m).N
    simpa only [pow_one, Nat.lt_one_iff, Fin.val_eq_zero_iff, forall_eq] using
      (N_pow_string_range X hx m 1 y).symm

@[simp] theorem coinvString_apply (x : string X hx m) :
    coinvString X hx m ((string X hx m).coinvProjection x) = x 0 := rfl

theorem coinvString_symm_apply (x : X) :
    (coinvString X hx m).symm x = (string X hx m).coinvProjection (gen X hx m 0 x) := by
  apply EquivLike.injective (coinvString X hx m)
  rw [(coinvString X hx m).apply_symm_apply, coinvString_apply, gen_apply, Fin.val_zero, ite_eq_left rfl]

theorem coinv_string : (string X hx m).coinv.Iso X := (coinvString X hx m).iso

def kerString : (string X hx m).ker.Equiv (X.tateWeil m) := by
  let f : (X.tateWeil m).Hom (string X hx m).ker :=
    (string X hx m).liftKer (genHom X hx m m) fun x => by
      rw [genHom_apply, N_gen, gen_of_lt _ _ _ (by omega)]
  have hi : Injective f := fun _ _ he =>
    gen_injective X hx m le_rfl (congrArg Subtype.val he)
  have hd : (X.tateWeil m).dim = (string X hx m).ker.dim := by
    rw [dim_ker, (coinv_string X hx m).dim, FRep.dim_tateWeil]
  exact (f.ofBijective (f.bijective_of_injective_of_dim hi hd)).symm

theorem kerString_symm_val (x : X) :
    ((kerString X hx m).symm x).val = gen X hx m m x := rfl

theorem kerString_apply (x : (string X hx m).ker) :
    kerString X hx m x = x.val (Fin.last m) := by
  obtain ⟨x, rfl⟩ := EquivLike.surjective (kerString X hx m).symm x
  rw [(kerString X hx m).apply_symm_apply, kerString_symm_val, gen_apply,
    Fin.val_last, ite_eq_left rfl]

theorem ker_string : (string X hx m).ker.Iso (X.tateWeil m) := (kerString X hx m).iso

@[simp] theorem iso_string_iff (hy : Y.OpenKer) (m : ℕ) :
    (string X hx m).Iso (string Y hy m) ↔ X.Iso Y :=
  ⟨fun h => (coinv_string ..).symm.trans (h.coinv.trans (coinv_string ..)),
   fun h => h.string ..⟩

variable {X hx m} {A : WD k W}

theorem Hom.injective_string (f : (string X hx m).Hom A)
    (h : Injective fun x => f (gen X hx m m x)) : Injective f := by
  rw [← injective_mapKer_iff]
  intro x y he
  obtain ⟨x, rfl⟩ := EquivLike.surjective (kerString X hx m).symm x
  obtain ⟨y, rfl⟩ := EquivLike.surjective (kerString X hx m).symm y
  exact congrArg _ (h (congrArg Subtype.val he))

theorem Hom.surjective_string (f : A.Hom (string X hx m))
    (h : Surjective fun x => f x 0) : Surjective f := by
  rw [← surjective_mapCoinv_iff]
  intro y
  obtain ⟨x, he⟩ := h (coinvString X hx m y)
  exact ⟨A.coinvProjection x, EquivLike.injective (coinvString X hx m) he⟩

variable (X hx m A)

/-- Criterion: a Weil map realizing chains of the correct length and total dimension. -/
theorem string_iso (f : X.Hom A.r)
    (hf : ∀ x, (A.N ^ (m + 1)) (f x) = 0)
    (hi : Injective fun x => (A.N ^ m) (f x))
    (hd : A.r.dim ≤ (m + 1) * X.dim) :
    (string X hx m).Iso A := by
  let g := fromString X hx m A f hf
  apply g.iso
  apply g.bijective_of_injective
  · apply g.injective_string
    simpa only [g, fromString_gen] using hi
  · rwa [dim_string]

end OAI.NumberTheory.Langlands.WD
