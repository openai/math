module

public import OAI.NumberTheory.ShaAV.MX.Setup
public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.Torus.Arch
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy

/-!
# Geometric arenas

Specify how to interpret arithmetic data from the point construction
as supplying switches in the sense of `ArenaV`. This says precisely
what is needed on each local inertia circle, apart from the finite
budgets, active branches etc. imposed in that interface.

Adapts ideas and code of `ShaFiniteness.Jets.Arena`.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.DynData

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

variable {X : AV} (A : DynData X)

/-- Monogenic variation on one inertia circle. There are models for
the points of a switch term up to common translation, by conjugates
of a single point in a local field; integral elements of that field
have polynomial records in `h`. -/
def Follows {q : Nat.Primes} (w : FinEmb A.K q) (τ : Gal(A.K/ℚ))
    (z : Gal(A.K/ℚ) → X) : Prop :=
  ∃ (e : ℂ ≃+* Cp q) (_ : ∀ x : A.K, e x = w (τ x))
    (L : Amb) (_ : A.K ≤ L) (a : X) (_ : X.Rat L a) (g : Gal(A.K/ℚ) → AutC),
    Fixes (g τ) L ∧
    (∀ σ, IsInertia w (σ * τ⁻¹) →
      X.Stable (g σ) ∧ z σ - z τ = X.act (g σ) a - a) ∧
    ∀ x ∈ L, ‖e x‖ ≤ 1 →
      ∃ f : Polynomial ℂ, (∀ i, ‖e (f.coeff i)‖ ≤ 1) ∧
        ∀ σ, IsInertia w (σ * τ⁻¹) → f.eval (A.h σ : ℂ) = g σ x

structure Valid (z : A.u.Index → Gal(A.K/ℚ) → X) : Prop where
  mem : ∀ i σ, z i σ ∈ A.Z
  height : ∀ i σ, X.height (z i σ) ≤ A.u.allowance i
  follows : ∀ q, A.Hot q →
    ∀ (w : FinEmb A.K q) (τ : Gal(A.K/ℚ)) (i : A.u.Index),
      (∀ σ, IsInertia w (σ * τ⁻¹) → z i σ = z i τ) ∨
      A.Follows w τ (z i)

def Hit (w : FinEmb A.K A.p) (σ : Gal(A.K/ℚ))
    (z : A.u.Index → X) (t : A.u.Index → A.u.Γ) : Prop :=
  ∃ e : ℂ ≃+* Cp A.p, (∀ x : A.K, e x = w (σ x)) ∧
    ∀ i, X.chord (.fin e) (z i - (A.tor (t i) : X)) 0 < 1

def arch (v : Arch A.K) : AutC := (Jets.extendInfinite v).choose

lemma arch_apply (v : Arch A.K) (x : A.K) : A.arch v x = v x :=
  (Jets.extendInfinite v).choose_spec x

def castTor {g h : ℕ} (e : g = h) : Xtor g ≃+ Xtor h :=
  e ▸ AddEquiv.refl _

lemma dist_castTor {g h : ℕ} (e : g = h) (x y : Xtor g) :
    dist (castTor e x) (castTor e y) = dist x y := by
  subst e; rfl

variable [ArchTorusKit] [X.Algebraic]

/-- Auxiliary torus identification, separately at each archimedean
world. Chordal comparison is uniform. -/
def torus (e : AutC) : X ≃+ Xtor A.u.dim :=
  (X.torus e).trans (castTor A.dim.symm)

lemma torus_dist_le (e : AutC) (x y : X) :
    dist (A.torus e x) (A.torus e y) ≤ X.torConst * X.chord (.inf e) x y := by
  simpa only [torus, AddEquiv.trans_apply, dist_castTor] using X.torus_dist_le e x y

lemma chord_le_torus (e : AutC) (x y : X) :
    X.chord (.inf e) x y ≤ X.torConst * dist (A.torus e x) (A.torus e y) := by
  simpa only [torus, AddEquiv.trans_apply, dist_castTor] using X.chord_le_torus e x y

def torsionGrid (d : ℕ) : X.torsion d ≃+ A.u.Grid d where
  toFun x := ⟨A.torus 1 x, mem_gridV.mpr (by
    rw [← map_nsmul, (X.mem_torsion d x).mp x.2, map_zero])⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  invFun x := ⟨(A.torus 1).symm x, (X.mem_torsion d _).mpr (by
    rw [← map_nsmul, x.val_killed, map_zero])⟩
  left_inv x := Subtype.ext ((A.torus 1).symm_apply_apply x)
  right_inv x := Subtype.ext ((A.torus 1).apply_symm_apply x)

def iso : A.u.Γ ≃+ A.u.Grid A.u.D := A.tor.trans (A.torsionGrid _)

/-- Points of the geometric grid. -/
def point (l : ℕ) : A.u.Grid (2^l) →+ X :=
  (X.torsion _).subtype.comp (A.torsionGrid _).symm.toAddMonoidHom

def lens (v : Arch A.K) : Xtor A.u.dim ≃+ Xtor A.u.dim :=
  (A.torus 1).symm.trans (A.torus (A.arch v))

/-- Arithmetic arena of this geometric data. -/
abbrev arena : ArenaV A.u A.K :=
  { A with
    Zone := X
    valid := A.Valid
    hit := A.Hit
    iso := A.iso
    lens := A.lens }

lemma point_injective (l : ℕ) : Function.Injective (A.point l) :=
  fun _ _ h => (A.torsionGrid _).symm.injective (Subtype.ext h)

lemma point_killed {l : ℕ} (a : A.u.Grid (2^l)) : (2^l : ℕ) • A.point l a = 0 :=
  ((A.torsionGrid _).symm a).2

lemma point_surjective (l : ℕ) (x : X) (hx : (2^l : ℕ) • x = 0) :
    ∃ a, A.point l a = x := by
  obtain ⟨a, ha⟩ := (A.torsionGrid (2^l)).symm.surjective ⟨x, hx⟩
  exact ⟨a, congrArg Subtype.val ha⟩

lemma point_mem {l : ℕ} (hl : 2^l ∣ A.u.D) (a : A.u.Grid (2^l)) :
    A.point l a ∈ A.Z := by
  apply A.full
  obtain ⟨d, hd⟩ := hl
  rw [hd, Nat.mul_comm, mul_smul, A.point_killed, smul_zero]

lemma torus_point {l : ℕ} (a : A.u.Grid (2^l)) :
    A.torus 1 (A.point l a) = a.val :=
  (A.torus 1).apply_symm_apply a

lemma torus_tor (t : A.u.Γ) :
    A.torus 1 (A.tor t) = (A.arena.iso t).val := rfl

lemma lens_point (v : Arch A.K) {l : ℕ} (a : A.u.Grid (2^l)) :
    A.torus (A.arch v) (A.point l a) = A.arena.lens v a := rfl

lemma lens_tor (v : Arch A.K) (t : A.u.Γ) :
    A.torus (A.arch v) (A.tor t) = A.arena.lens v (A.arena.iso t) :=
  congrArg (A.torus (A.arch v)) ((A.torus 1).symm_apply_apply (A.tor t)).symm

lemma valid {M : Type} (S : SwitchV A.arena M) : A.Valid S.z :=
  S.valid

end SAV.MX.DynData
