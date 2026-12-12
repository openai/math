module

public import OAI.NumberTheory.Transcendence.Geo.Log.Symbol
import OAI.NumberTheory.Transcendence.Geo.Log.Ordinary
import OAI.NumberTheory.Transcendence.Geo.Log.Wedge
import OAI.NumberTheory.Transcendence.Geo.Log.UnitDlog

/-!
# Clearing ordinary-to-log

Ordinary forms inject even allowing the values of some chart elements
to be zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogResidue

open Analytic Diff Prelog Function

variable {A B : Type} [CommRing A] [Algebra ℂ A] [HolRing A] {P : Prelog A}
  [CommRing B] [Algebra ℂ B] [HolRing B] {Q : Prelog B}

variable {ι : Type} {z : ι → P.M}

open Multiplicative

lemma lift_free (hz : P.IsFreeChart z) {V : Type} [AddCommGroup V] [Module A V]
    (v : (ord A).Omega →ₗ[A] V) (t : ι → V)
    (ht : ∀ j, v ((ord A).dx (P.α (z j))) = P.α (z j) • t j) :
    ∃ w : (hol P).Omega →ₗ[A] V, (∀ a, w ((hol P).dx a) = v ((ord A).dx a)) ∧
      ∀ j, w ((hol P).dlog (z j)) = t j := by
  have q : (hol P).IsOrd (.id _) (fun a => v ((ord A).dx a)) :=
    (ordinary_isOrd (D := hol P)).mp ((ordinary_isOrd (D := ord A)).mpr
      ((ord A).isDeriv.map v).isOrd)
  let e (j) : q.graph.M := ⟨(P.α (z j), ofAdd (t j)), ht j⟩
  let f := hz.desc (f := RingHom.id A) q.graph_isLog e (fun _ => rfl)
  have h := q.combine (q.graphPart f) (fun _ => False.elim)
  refine ⟨h.lift, h.lift_dx, fun j => (h.lift_dlog _).trans ?_⟩
  dsimp only [f]
  erw [hz.desc_gen]
  rfl

omit [Algebra ℂ A] [HolRing A] in
private lemma scale {D : Diff P} (p : A) (w : D.Forms) (i : ℤ) (hw : w ∈ D.cdga.deg i) :
    (gaMap (p • (LinearMap.id : D.Omega →ₗ[A] _))).f w = (p ^ i.toNat) • w := by
  refine GA.Exterior.deg_induction hw ?_ ?_ ?_ ?_
  · intro; rw [map_zero, smul_zero]
  · intro a
    change (gaMap (p • (LinearMap.id : D.Omega →ₗ[A] _))).f (D.of a) = (_ : A) • D.of a
    rw [gaMap_of]; simp
  · intro x j y hy ih
    change y ∈ D.cdga.deg j at hy
    rcases lt_or_ge j 0 with h|h
    · rw [show y = 0 by simpa [D.cdga_nonneg j h] using hy, mul_zero, map_zero, smul_zero]
    · let y' : D.Forms := y
      change (gaMap (p • (LinearMap.id : D.Omega →ₗ[A] _))).f (D.ι x * y') =
        p ^ (j + 1).toNat • (D.ι x * y')
      have hι : (gaMap (p • (LinearMap.id : D.Omega →ₗ[A] _))).f (D.ι x) = p • D.ι x := by
        rw [gaMap_ι, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      have hy' : (gaMap (p • (LinearMap.id : D.Omega →ₗ[A] _))).f y' = (p ^ j.toNat) • y' := ih
      rw [map_mul, hι, hy', smul_mul_assoc, mul_smul_comm, smul_smul,
        show (j+1).toNat = j.toNat+1 by omega, pow_succ']
  · intro i x y hx hy ih ik; rw [map_add, ih, ik, smul_add]

lemma injective_incl [Finite ι] [IsDomain A] [Module.Free A (ord A).Omega]
    (hp : P.IsLog) (hz : P.IsFreeChart z) :
    Injective (incl hp).f := by
  classical
  cases nonempty_fintype ι
  let a := P.α ∘ z
  let s := Finset.univ.filter (fun j => a j ≠ 0)
  let p := ∏ j ∈ s, a j
  have pn : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ hj => (Finset.mem_filter.mp hj).2)
  let v : (ord A).Omega →ₗ[A] _ := p • LinearMap.id
  have ex (j) : ∃ t, v ((ord A).dx (a j)) = a j • t := by
    change ∃ t, p • (ord A).dx (a j) = a j • t
    by_cases h : a j = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨r, hr⟩ : a j ∣ p := Finset.dvd_prod_of_mem a (by simpa [s])
    rw [hr, mul_smul]
    exact ⟨_, rfl⟩
  choose t ht using ex
  obtain ⟨w, hw, -⟩ := lift_free hz v t ht
  have e (x) : (gaMap w).f ((incl hp).f x) = (gaMap v).f x := by
    induction x using units_forms_induction with
    | of => rw [incl_of, gaMap_of, gaMap_of]
    | Dx => rw [incl_Dx, ← ι_dx, ← ι_dx, gaMap_ι, gaMap_ι, hw]
    | mul _ _ h k | add _ _ h k => simp [h, k]
  intro x y h
  refine (ord A).graded.ext (fun i => ?_)
  let piece (b) : (ord A).cdga.Piece i := ⟨_, (ord A).graded.proj_mem i b⟩
  have := (ord A).piece_free (Module.Free.chooseBasis ..) i
  suffices piece x = piece y from congrArg GA.Piece.val this
  refine smul_right_injective _ (pow_ne_zero i.toNat pn) (GA.Piece.ext ?_)
  change p ^ i.toNat • (ord A).graded.proj i x = p ^ i.toNat • (ord A).graded.proj i y
  rw [← scale p _ i ((ord A).graded.proj_mem i x),
    ← scale p _ i ((ord A).graded.proj_mem i y), ← e, ← e,
    (incl hp).map_proj (ord A).graded (hol P).graded,
    (incl hp).map_proj (ord A).graded (hol P).graded, h]

end OAI.NumberTheory.Transcendence.LogResidue
