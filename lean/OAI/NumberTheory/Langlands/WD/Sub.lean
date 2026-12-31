module

public import OAI.NumberTheory.Langlands.WDOps

/-!
# Subobjects and quotients of pairs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W)

/-- N-stability. -/
def Stable (S : D.r.Subrep) : Prop := ∀ ⦃x⦄, x ∈ S → D.N x ∈ S

variable (S : D.r.Subrep)

/-- Subpair. -/
@[instance_reducible]
def sub (h : D.Stable S) : WD k W :=
  of (D.r.sub S) (D.openKer.sub S)
    (D.N.restrict (p := S.toSubmodule) h)
    (fun g x => Subtype.ext (D.relation g x.1))

@[simp] theorem r_sub (h : D.Stable S) : (D.sub S h).r = D.r.sub S := rfl


/-- Quotient pair. -/
@[instance_reducible]
def quot (h : D.Stable S) : WD k W :=
  of (D.r.quot S) (D.openKer.quot S)
    (S.toSubmodule.mapQ S.toSubmodule D.N h)
    (by
      intro g y
      obtain ⟨x, rfl⟩ := S.toSubmodule.mkQ_surjective y
      exact congrArg S.toSubmodule.mkQ (D.relation g x))

@[simp] theorem r_quot (h : D.Stable S) : (D.quot S h).r = D.r.quot S := rfl

/-- Inclusion. -/
def subtype (h : D.Stable S) : (D.sub S h).Hom D :=
  ⟨⟨S.toSubmodule.subtype, fun _ => rfl⟩, fun _ => rfl⟩

/-- Projection. -/
def mkQ (h : D.Stable S) : D.Hom (D.quot S h) :=
  ⟨⟨S.toSubmodule.mkQ, fun _ => LinearMap.ext fun _ => rfl⟩, fun _ => rfl⟩

theorem shortExact_quot (h : D.Stable S) :
    ShortExact (D.subtype S h) (D.mkQ S h) where
  injective := Subtype.val_injective
  surjective := S.toSubmodule.mkQ_surjective
  exact x := by
    change S.toSubmodule.mkQ x = 0 ↔ ∃ y : S.toSubmodule, y.1 = x
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩

/-- Kernel of N to the power n. -/
def kerPow (n : ℕ) : D.r.Subrep where
  toSubmodule := LinearMap.ker (D.N ^ n)
  apply_mem_toSubmodule g x hx := by
    change (D.N ^ n) x = 0 at hx
    have h := D.relation_power g n x
    rw [hx, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (zpow_ne_zero _ (cast_q_ne_zero W)))

/-- Image of N to the power n. -/
def rangePow (n : ℕ) : D.r.Subrep where
  toSubmodule := LinearMap.range (D.N ^ n)
  apply_mem_toSubmodule g _ hy := by
    obtain ⟨x, rfl⟩ := hy
    rw [D.relation_power]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- Kernel of N. -/
def kerSub : D.r.Subrep where
  toSubmodule := LinearMap.ker D.N
  apply_mem_toSubmodule g x hx := by
    change D.N x = 0 at hx
    have h := D.relation g x
    rw [hx, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (zpow_ne_zero _ (cast_q_ne_zero W))

/-- Image of N. -/
def rangeSub : D.r.Subrep where
  toSubmodule := LinearMap.range D.N
  apply_mem_toSubmodule g _ hy := by
    obtain ⟨x, rfl⟩ := hy
    rw [D.relation]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩

theorem stable_kerPow (n : ℕ) : D.Stable (D.kerPow n) := by
  intro x hx
  change (D.N ^ n) x = 0 at hx
  change (D.N ^ n) (D.N x) = 0
  rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hx, map_zero]

theorem stable_rangePow (n : ℕ) : D.Stable (D.rangePow n) := by
  rintro _ ⟨x, rfl⟩
  rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply]
  exact ⟨_, rfl⟩

theorem stable_kerSub : D.Stable D.kerSub := by
  intro x hx
  change D.N x = 0 at hx
  rw [hx]
  exact map_zero _

theorem stable_rangeSub : D.Stable D.rangeSub :=
  fun _ _ => ⟨_, rfl⟩

/-- Kernel of monodromy as a Weil representation. -/
@[instance_reducible]
def ker : FRep k W := D.r.sub D.kerSub

/-- Cokernel of monodromy (coinvariants). -/
@[instance_reducible]
def coinv : FRep k W := D.r.quot D.rangeSub

theorem openKer_ker : D.ker.OpenKer := D.openKer.sub _
theorem openKer_coinv : D.coinv.OpenKer := D.openKer.quot _

def kerInclusion : D.ker.Hom D.r := (D.subtype _ D.stable_kerSub).r
def coinvProjection : D.r.Hom D.coinv := (D.mkQ _ D.stable_rangeSub).r

theorem kerInclusion_injective : Function.Injective D.kerInclusion := Subtype.val_injective

theorem coinvProjection_surjective : Function.Surjective D.coinvProjection :=
  D.rangeSub.toSubmodule.mkQ_surjective

theorem coinvProjection_eq_zero (x : D) :
    D.coinvProjection x = 0 ↔ x ∈ LinearMap.range D.N := by
  change D.rangeSub.toSubmodule.mkQ x = 0 ↔ _
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; rfl

/-- Increasing filtration on coinvariants, by string length ≤ n. -/
def coinvFil (n : ℕ) : D.coinv.Subrep where
  toSubmodule := (LinearMap.ker (D.N ^ n)).map D.coinvProjection.toLinearMap
  apply_mem_toSubmodule g _ hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨_, (D.kerPow n).apply_mem_toSubmodule g hx,
      D.coinvProjection.isIntertwining _ _ _ _⟩

end OAI.NumberTheory.Langlands.WD
