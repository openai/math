module

public import OAI.NumberTheory.Langlands.WD.Subobject
public import OAI.NumberTheory.Langlands.WDTate

/-!
# Monodromy kernel and cokernel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (A B C : WD k W)

open Function

/-! ### Power kernels and images -/

@[simp] theorem mem_kerPow {n : ℕ} {x : A} :
    x ∈ A.kerPow n ↔ (A.N ^ n) x = 0 := Iff.rfl

theorem mem_rangePow {n : ℕ} {x : A} :
    x ∈ A.rangePow n ↔ ∃ y, (A.N ^ n) y = x := Iff.rfl

@[simp] theorem mem_kerSub {x : A} :
    x ∈ A.kerSub ↔ A.N x = 0 := Iff.rfl

theorem mem_rangeSub {x : A} :
    x ∈ A.rangeSub ↔ ∃ y, A.N y = x := Iff.rfl

@[simp] theorem kerPow_one : A.kerPow 1 = A.kerSub := by
  apply SetLike.ext; simp

@[simp] theorem rangePow_one : A.rangePow 1 = A.rangeSub := by
  apply SetLike.ext; simp [mem_rangePow, mem_rangeSub]

theorem kerPow_mono : Monotone A.kerPow := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [mem_kerPow] at hx ⊢
  rw [pow_succ', Module.End.mul_apply, hx, map_zero]

theorem rangePow_anti : Antitone A.rangePow := by
  apply antitone_nat_of_succ_le
  rintro n _ ⟨x, rfl⟩
  rw [pow_succ, Module.End.mul_apply]
  exact ⟨_, rfl⟩

theorem N_pow_dim : A.N ^ A.r.dim = 0 := by
  obtain ⟨m, hm⟩ := A.nilpotent
  have h := A.N.ker_pow_le_ker_pow_finrank m
  rw [hm, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

@[simp] theorem kerPow_dim : A.kerPow A.r.dim = ⊤ := by
  apply SetLike.ext; simp [N_pow_dim]

@[simp] theorem rangePow_dim : A.rangePow A.r.dim = ⊥ := by
  apply SetLike.ext; simp [mem_rangePow, N_pow_dim, eq_comm]

variable {A B} in
theorem Hom.mem_kerPow (f : A.Hom B) {n : ℕ} {x : A} (h : x ∈ A.kerPow n) :
    f x ∈ B.kerPow n := by
  rw [WD.mem_kerPow] at *
  rw [← map_N_pow, h, map_zero]

variable {A B} in
theorem Hom.mem_rangePow (f : A.Hom B) {n : ℕ} {x : A} (h : x ∈ A.rangePow n) :
    f x ∈ B.rangePow n := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨_, (f.map_N_pow n y).symm⟩

/-! ### The four-term exact sequence at monodromy -/

theorem ses_range_coinv : (A.r.sub A.rangeSub).SES A.r A.coinv := A.r.ses_sub_quot _

/-- Monodromy onto image. -/
def toRange : (A.r.tateWeil 1).Hom (A.r.sub A.rangeSub) :=
  FRep.Hom.mk' _ _ (A.N.codRestrict _ (fun x => ⟨x, rfl⟩)) fun g x =>
    Subtype.ext (by
      change A.N ((A.r.tateWeil 1).ρ g x) = A.r.ρ g (A.N x)
      rw [A.r.tateWeil_apply, zpow_one, map_smul, A.relation])

theorem shortExact_toRange :
    FRep.ShortExact (A.kerInclusion.tateWeil 1) A.toRange where
  injective := A.kerInclusion_injective
  surjective := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  exact x := by
    rw [Subtype.ext_iff]
    change x ∈ A.kerSub ↔ ∃ y : A.ker, y.val = x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

theorem ses_ker_range :
    (A.ker.tateWeil 1).SES (A.r.tateWeil 1) (A.r.sub A.rangeSub) :=
  A.shortExact_toRange.ses

theorem dim_ker : A.ker.dim = A.coinv.dim := by
  have h : A.r.dim = A.ker.dim + (A.r.sub A.rangeSub).dim := A.ses_ker_range.dim
  have := A.ses_range_coinv.dim
  omega

theorem dim_coinv_le : A.coinv.dim ≤ A.r.dim := by
  rw [A.ses_range_coinv.dim]
  exact Nat.le_add_left _ _

/-! ### Universal properties -/

@[simp] theorem coinvProjection_N (x : A) : A.coinvProjection (A.N x) = 0 :=
  (A.coinvProjection_eq_zero _).mpr ⟨x, rfl⟩

theorem N_kerInclusion (x : A.ker) : A.N (A.kerInclusion x) = 0 := x.property

section
variable {X : FRep k W}

def liftKer (f : X.Hom A.r) (hf : ∀ x, A.N (f x) = 0) : X.Hom A.ker :=
  f.codRestrict _ hf

@[simp] theorem liftKer_val (f : X.Hom A.r) (hf) (x : X) :
    (A.liftKer f hf x).val = f x := rfl

def liftCoinv (f : A.r.Hom X) (hf : ∀ x, f (A.N x) = 0) : A.coinv.Hom X :=
  f.liftQ A.rangeSub (by rintro _ ⟨x, rfl⟩; exact hf x)

@[simp] theorem liftCoinv_apply (f : A.r.Hom X) (hf) (x : A) :
    A.liftCoinv f hf (A.coinvProjection x) = f x := rfl

end

variable {A B C}

namespace Hom

/-- Induced map on kernels. -/
def mapKer (f : A.Hom B) : A.ker.Hom B.ker :=
  B.liftKer (f.r.comp A.kerInclusion) fun x => by
    change B.N (f (A.kerInclusion x)) = 0
    rw [← map_N, N_kerInclusion, map_zero]

/-- Induced map on coinvariants. -/
def mapCoinv (f : A.Hom B) : A.coinv.Hom B.coinv :=
  A.liftCoinv (B.coinvProjection.comp f.r) fun x => by
    change B.coinvProjection (f (A.N x)) = 0
    rw [map_N, coinvProjection_N]

@[simp] theorem mapKer_val (f : A.Hom B) (x : A.ker) :
    (f.mapKer x).val = f x.val := rfl

@[simp] theorem mapCoinv_apply (f : A.Hom B) (x : A) :
    f.mapCoinv (A.coinvProjection x) = B.coinvProjection (f x) := rfl

theorem injective_mapKer_iff (f : A.Hom B) : Injective f.mapKer ↔ Injective f := by
  constructor
  · intro h
    suffices ∀ n : ℕ, ∀ x : A, (A.N ^ n) x = 0 → f x = 0 → x = 0 by
      rw [injective_iff_map_eq_zero]
      exact fun x => this A.r.dim x (by rw [N_pow_dim]; rfl)
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hn hf
      rw [pow_succ, Module.End.mul_apply] at hn
      let y : A.ker := ⟨x, ih _ hn (by rw [map_N, hf, map_zero])⟩
      have : y = 0 := h (by rw [map_zero]; exact Subtype.ext hf)
      exact congrArg Subtype.val this
  · intro h x y he
    exact Subtype.ext (h (congrArg Subtype.val he))

theorem surjective_mapCoinv_iff (f : A.Hom B) : Surjective f.mapCoinv ↔ Surjective f := by
  constructor
  · intro h
    have aux (n : ℕ) (y : B) : ∃ (x : A) (z : B), y = f x + (B.N ^ n) z := by
      induction n generalizing y with
      | zero => exact ⟨0, y, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht⟩ := h (B.coinvProjection y)
        obtain ⟨x, rfl⟩ := A.coinvProjection_surjective t
        rw [mapCoinv_apply] at ht
        have hz : B.coinvProjection (y - f x) = 0 := by rw [map_sub, ht, sub_self]
        obtain ⟨y', hy'⟩ := (B.coinvProjection_eq_zero _).mp hz
        obtain ⟨x', z, rfl⟩ := ih y'
        refine ⟨x + A.N x', z, ?_⟩
        rw [map_add, map_N, add_assoc, pow_succ', Module.End.mul_apply, ← map_add, hy']
        exact (add_sub_cancel _ _).symm
    intro y
    obtain ⟨x, z, rfl⟩ := aux B.r.dim y
    rw [N_pow_dim, LinearMap.zero_apply, add_zero]
    exact ⟨x, rfl⟩
  · intro h y
    obtain ⟨y, rfl⟩ := B.coinvProjection_surjective y
    obtain ⟨x, rfl⟩ := h y
    exact ⟨A.coinvProjection x, rfl⟩

end Hom

def Equiv.mapKer (e : A.Equiv B) : A.ker.Equiv B.ker :=
  e.toHom.mapKer.ofBijective
    ⟨(e.toHom.injective_mapKer_iff).mpr e.injective,
      fun y => ⟨e.symm.toHom.mapKer y, Subtype.ext (e.apply_symm_apply y.val)⟩⟩

@[simp] theorem Equiv.mapKer_val (e : A.Equiv B) (x : A.ker) :
    (e.mapKer x).val = e x.val := rfl

def Equiv.mapCoinv (e : A.Equiv B) : A.coinv.Equiv B.coinv :=
  e.toHom.mapCoinv.ofBijective (e.toHom.mapCoinv.bijective_of_surjective_of_dim
    (e.toHom.surjective_mapCoinv_iff.mpr e.surjective)
    (by rw [← A.dim_ker, ← B.dim_ker]; exact e.mapKer.iso.dim))

@[simp] theorem Equiv.mapCoinv_apply (e : A.Equiv B) (x : A) :
    e.mapCoinv (A.coinvProjection x) = B.coinvProjection (e x) := rfl

theorem Iso.ker : A.Iso B → A.ker.Iso B.ker
  | ⟨e⟩ => e.mapKer.iso

theorem Iso.coinv : A.Iso B → A.coinv.Iso B.coinv
  | ⟨e⟩ => e.mapCoinv.iso

variable (A)

@[simp] theorem dim_ker_eq_zero : A.ker.dim = 0 ↔ A.r.dim = 0 := by
  rw [FRep.dim_eq_zero_iff, FRep.dim_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => Subtype.val_injective.subsingleton⟩
  have : Injective (0 : A.Hom A) := Hom.injective_mapKer_iff _ |>.mp (injective_of_subsingleton _)
  exact ⟨fun _ _ => this rfl⟩

@[simp] theorem dim_coinv_eq_zero : A.coinv.dim = 0 ↔ A.r.dim = 0 := by
  rw [← dim_ker, dim_ker_eq_zero]

@[simp] theorem dim_ker_eq : A.ker.dim = A.r.dim ↔ A.N = 0 := by
  rw [ker, FRep.dim_sub_eq, Subrepresentation.ext_iff]
  exact LinearMap.ker_eq_top

@[simp] theorem dim_coinv_eq : A.coinv.dim = A.r.dim ↔ A.N = 0 := by
  rw [← dim_ker, dim_ker_eq]

theorem ker_of_N_eq_zero (h : A.N = 0) : A.ker.Iso A.r :=
  ⟨A.kerInclusion.ofBijective
    (A.kerInclusion.bijective_of_injective_of_dim A.kerInclusion_injective
      (A.dim_ker_eq.mpr h))⟩

theorem coinv_of_N_eq_zero (h : A.N = 0) : A.coinv.Iso A.r := by
  symm
  exact ⟨A.coinvProjection.ofBijective
    (A.coinvProjection.bijective_of_surjective_of_dim A.coinvProjection_surjective
      (A.dim_coinv_eq.mpr h).symm)⟩

end OAI.NumberTheory.Langlands.WD
