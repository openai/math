module

public import OAI.Yamabe.Continuation.SphereProduct

namespace OAI

/-!
# Wang derivation and rational periodicity

For the path fibration over S³ (more generally for acyclic-total-space
clutched bundles), take two restrictions φ, ψ to the overlap, normalized
to agree at one fiber. The difference is of the form
ψ(y) − φ(y) = s φ(Dy) by the product formula at n=2.
The square-zero property and commutativity with s make D a derivation.
Mayer–Vietoris implies that D is injective in positive degrees and has
a slice x of degree 2 (Dx = 1). Consequently one has an Euler formula
x Dy = (|y|/2) y; this gives the periodicity of multiplication by x.

D is only used relationally below.
-/

set_option autoImplicit false

namespace Yamabe.Continuation.RationalCohomology.LoopCohomology

open TopologicalSpace Yamabe.Cohomology.AlexanderSpanier

variable {F : Type} [TopologicalSpace F]

@[expose] public def Periodic (F : Type) [TopologicalSpace F] : Prop :=
  ∃ x : H F, (cochainComplex F).ClassHasDegree 2 x ∧ ∀ k : ℤ,
    (∀ y : H F, (cochainComplex F).ClassHasDegree k y → x*y = 0 → y = 0) ∧
    (k+2 ≥ 1 → ∀ z : H F, (cochainComplex F).ClassHasDegree (k+2) z → ∃ y : H F, (cochainComplex F).ClassHasDegree k y ∧ x*y = z)

private theorem periodic_of_slice {B : Type} [Ring B] [Algebra ℚ B]
    (φ ψ : H F →ₐ[ℚ] B) {x : H F} {s : B} (hx : (cochainComplex F).ClassHasDegree 2 x)
    (hslice : ψ x - φ x = s) (nil : s*s = 0) (comm : φ x * s = s * φ x)
    (hex : ∀ (k : ℤ) y, (cochainComplex F).ClassHasDegree k y →
      ∃ z, (cochainComplex F).ClassHasDegree (k-2) z ∧ ψ y - φ y = s * φ z)
    (hinj : ∀ (k : ℤ), 0 < k → ∀ y, (cochainComplex F).ClassHasDegree k y → ψ y = φ y → y = 0)
    (hcoef : ∀ z, s * φ z = 0 → z = 0) :
    Periodic F := by
  have step (y z) (hd : ψ y - φ y = s * φ z) :
      ψ (x*y) - φ (x*y) = s * φ (y + x*z) := by
    rw [map_mul, map_mul, sub_eq_iff_eq_add.mp hslice, sub_eq_iff_eq_add.mp hd,
      add_mul, mul_add, mul_add, ← mul_assoc s, nil, zero_mul, zero_add,
      ← mul_assoc (φ x), comm, ← add_assoc, add_sub_cancel_right,
      map_add, map_mul, mul_add, mul_assoc]
  have euler (k : ℤ) (y z) (hy : (cochainComplex F).ClassHasDegree k y) (hz : (cochainComplex F).ClassHasDegree (k-2) z)
      (hd : ψ y - φ y = s * φ z) :
      x*z = ((k : ℚ)/2) • y := by
    induction hk' : k.toNat using Nat.strong_induction_on generalizing k y z with
    | h n ih =>
      rcases lt_trichotomy k 0 with hk|rfl|hk
      · rw [H.Z_negative k hk y hy, H.Z_negative (k-2) (by omega) z hz, mul_zero, smul_zero]
      · rw [H.Z_negative (0-2) (by decide) z hz]; simp
      obtain ⟨w, hw, hd'⟩ := hex (k-2) z hz
      have rec' := ih (k-2).toNat (by omega) (k-2) z w hz hw hd' rfl
      have hw' : z + x*w = ((k : ℚ)/2) • z := by
        rw [rec']
        push_cast
        rw [sub_div, show (2 : ℚ)/2 = 1 by norm_num, sub_smul, one_smul, add_sub_cancel]
      have hxz : (cochainComplex F).ClassHasDegree k (x*z) := by simpa using hx.mul hz
      apply sub_eq_zero.mp
      apply hinj k hk _ (hxz.sub (hy.smul _))
      rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub, step z w hd', hw',
        map_smul, map_smul, map_smul, ← smul_sub, hd, mul_smul_comm]
  refine ⟨x, hx, fun k => ⟨fun y hy he => ?_, fun hk y hy => ?_⟩⟩
  · rcases lt_or_ge k 0 with hk | hk
    · exact H.Z_negative k hk y hy
    obtain ⟨z, hz, hd⟩ := hex k y hy
    have h := step y z hd
    rw [he, map_zero, map_zero, sub_zero, euler k y z hy hz hd] at h
    have hky : (1 + (k : ℚ)/2) • y = 0 := by rw [add_smul, one_smul]; exact hcoef _ h.symm
    exact (smul_eq_zero.mp hky).resolve_left (by positivity)
  · obtain ⟨z, hz, hd⟩ := hex (k+2) y hy
    have h := euler (k+2) y z hy hz hd
    rw [add_sub_cancel_right] at hz
    refine ⟨((↑(k+2 : ℤ) : ℚ)/2)⁻¹ • z, hz.smul _, ?_⟩
    have hk' : (↑(k+2 : ℤ) : ℚ)/2 ≠ 0 :=
      (div_pos (Int.cast_pos.mpr (by omega)) (by norm_num)).ne'
    rw [mul_smul_comm, h, inv_smul_smul₀ hk']

section cover

variable {X : Type} [TopologicalSpace X] [NormalSpace X]
    {u v : Set X} (c : Cover u v) (p : C(u, F)) (q : C(v, F))
    (hp : Function.Bijective (H.pull p)) (hq : Function.Bijective (H.pull q))
    (hZ : ∀ k : ℤ, 0 < k → (cochainComplex X).Vanishes k)

local notation "φ" => H.pull (p.comp (L u v))
local notation "ψ" => H.pull (q.comp (R u v))

include c hp hZ

private theorem delta_injective (k : ℤ) (hk : 0 < k) (y : H F)
    (hy : (cochainComplex F).ClassHasDegree k y) (h : ψ y = φ y) : y = 0 := by
  rw [H.pull_comp, H.pull_comp] at h
  obtain ⟨a, ha, -⟩ := c.lift h.symm
  apply hp.1
  calc
    H.pull p y = H.pull (incl u) ((cochainComplex X).π k a) := by
      rw [← H.π_pull, ha, H.π_pull, hy.eq]
    _ = H.pull p 0 := by rw [hZ k hk _ ((cochainComplex X).classHasDegree_π k a), map_zero, map_zero]

include hq

private theorem periodic_cover
    (s : H ↥(u ∩ v)) (frame : SphereBasis 2 (p.comp (L u v)) s)
    (nil : s*s = 0) (comm : ∀ a : H ↥(u ∩ v), (cochainComplex ↥(u ∩ v)).ClassHasDegree 2 a → a*s = s*a)
    (ε : H ↥(u ∩ v) →ₐ[ℚ] H F) (zero : ε s = 0)
    (left : ∀ a, ε (φ a) = a) (right : ∀ a, ε (ψ a) = a) :
    Periodic F := by
  have ds : (cochainComplex ↥(u ∩ v)).ClassHasDegree 2 s := by simpa using frame.deg
  obtain ⟨x, hx, hslice⟩ : ∃ x, (cochainComplex F).ClassHasDegree 2 x ∧ ψ x - φ x = s := by
    obtain ⟨l, r, hlr⟩ := (c.atInter (-s)).mp
      (hZ (2+1) (by decide) _ (c.on_δ ds.neg))
    obtain ⟨a, rfl⟩ := hp.2 l
    obtain ⟨b, rfl⟩ := hq.2 r
    rw [← H.pull_comp, ← H.pull_comp] at hlr
    have e : ψ b - φ a = s := by rw [← neg_sub, hlr, neg_neg]
    have hba := congrArg ε e
    rw [map_sub, left, right, zero, sub_eq_zero] at hba
    subst b
    exact ⟨_, (cochainComplex F).classHasDegree_π 2 a, by rw [← H.π_pull, ← H.π_pull, ← map_sub, e, ds.eq]⟩
  refine periodic_of_slice φ ψ hx hslice nil (comm _ (hx.H_pull _))
    ?_ (delta_injective c p q hp hZ) ?_
  · intro k y hy
    have hd : (cochainComplex ↥(u ∩ v)).ClassHasDegree k (ψ y) := hy.H_pull _
    obtain ⟨a, z, -, hz, e⟩ := frame.span_on hd
    have hay := congrArg ε e
    rw [map_add, left, map_mul, zero, zero_mul, add_zero, right] at hay
    subst a
    exact ⟨z, by simpa using hz, by rw [← e, add_sub_cancel_left]⟩
  · intro z hz
    exact (frame.ker (a := 0) (b := z) (by rw [hz, add_zero, map_zero])).2

end cover

/-- Degree-two commutativity input. -/
@[expose] public def GradedCommutative : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (a b : H Y),
    (cochainComplex Y).ClassHasDegree 2 a → (cochainComplex Y).ClassHasDegree 2 b → a*b = b*a

public theorem Clutched.periodic (hi : HomotopyInvariant) (hc : GradedCommutative)
    {X : Type} [TopologicalSpace X] [MetrizableSpace X] [ContractibleSpace X]
    (h : Clutched X F) : Periodic F := by
  obtain ⟨u, v, hu, hv, huv, p, q, hp, hq, W, _, hw, e, ep, b, eq⟩ := h
  have c : Cover u v := ⟨hu, hv, huv⟩
  obtain ⟨s, frame, hs⟩ := thickFrame (p := p.comp (L u v)) hi hw e ep
  obtain ⟨nil, zero⟩ := hs (by decide)
  let i : C(F, ↥(u ∩ v)) := ⟨fun y => e.symm (b, y), by fun_prop⟩
  have ib (y) : (e (i y)).1 = b := by simp [i]
  have left : (p.comp (L u v)).comp i = .id F :=
    ContinuousMap.ext fun y => (ep (i y)).symm.trans (by simp [i])
  have right : (q.comp (R u v)).comp i = .id F :=
    ContinuousMap.ext fun y => (eq (i y) (ib y)).symm.trans (by simp [i])
  exact periodic_cover c p q (hp.iso hi) (hq.iso hi)
    (fun _ hk => contractibleZ hi hk.ne') s frame nil
    (fun _ ha => hc _ _ ha frame.deg) (H.pull i) (zero b i ib)
    (fun _ => by rw [← H.pull_comp, left, H.pull_id])
    (fun _ => by rw [← H.pull_comp, right, H.pull_id])

end Yamabe.Continuation.RationalCohomology.LoopCohomology

end OAI
