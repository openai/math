module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference

/-!
# Adding a transverse slice

A pointwise criterion for a divisor to be transverse to an SNC divisor.
-/

@[expose] public section
noncomputable section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

variable {X S : Scheme.{0}} {f : X ⟶ S} {x : X} {ι : Type}
  {D : ι → X.IdealSheafData} {I : X.IdealSheafData}

/-- The transverse slice condition at x (assuming SNC at x): either
the slice doesn't meet x, or it's an extra coordinate. -/
def SliceAt (f : X ⟶ S) (x : X) (D : ι → X.IdealSheafData) (u : X.Os x) : Prop :=
  IsUnit u ∨ ∃ z : active x D → X.Os x, f.Coord x (Option.elim · u z) ∧
    ∀ i : active x D, (D i).stalk x = Ideal.span {z i}

theorem SNCAt.option_of_inactive (h : f.SNCAt x D) (hI : x ∉ I.support) :
    f.SNCAt x (Option.elim · I D) := by
  have := h.finite
  let e : active x (Option.elim · I D) → ι
    | ⟨none, hi⟩ => (hI hi).elim
    | ⟨some i, _⟩ => i
  have he (i) : some (e i) = i.val := by
    obtain ⟨_ | _, h⟩ := i
    · exact (hI h).elim
    · rfl
  refine h.of_eventually_eq (e := e) (fun i j hij => Subtype.ext ?_) (fun i => ?_)
  · rw [← he i, ← he j, hij]
  · rw [← he i]
    exact .of_forall fun _ => rfl

theorem SNCAt.option (h : f.SNCAt x D) (hI : FGAt x I.stalk)
    {u : X.Os x} (e : I.stalk x = Ideal.span {u}) (hu : f.SliceAt x D u) :
    f.SNCAt x (Option.elim · I D) := by
  obtain hu | ⟨z, hc, hz⟩ := hu
  · exact h.option_of_inactive ((mem_support_iff_stalk_ne_top I).not.mpr
      (not_ne_iff.mpr (e.trans (Ideal.span_singleton_eq_top.mpr hu))))
  have := h.finite
  let a : active x (Option.elim · I D) → Option (active x D)
    | ⟨none, _⟩ => none
    | ⟨some i, hi⟩ => some ⟨i, hi⟩
  have ha (i) : (a i).map Subtype.val = i.val := by obtain ⟨_ | _, _⟩ := i <;> rfl
  refine SNCAt.of_coord ?_ hc (e := a) ?_ ?_
  · rintro ⟨_ | i, _⟩
    · exact hI
    · exact h.fgAt i
  · intro i j hij
    exact Subtype.ext (by rw [← ha, ← ha, hij])
  · rintro ⟨_ | i, hi⟩
    · exact e
    · exact hz ⟨i, hi⟩

theorem Coord.option_of_tangent {K : Type} [Field K] {p : X.pt K}
    {z : ι → X.Os p.support} {u : X.Os p.support} (h : f.Coord p.support z)
    (v : f.Tangent p) (hv : ∀ i, v (z i) = 0) (hu : v u ≠ 0) :
    f.Coord p.support (Option.elim · u z) := by
  refine (coord_iff_surjective_tangentEval p h.smoothAt _).mpr fun t => ?_
  obtain ⟨w, hw⟩ := h.surjective_tangentEval (t ∘ some)
  refine ⟨w + ((t none - w u) / v u) • v, ?_⟩
  funext i
  rw [tangentEval_apply, RingHom.Tangent.add_apply, RingHom.Tangent.smul_apply]
  obtain _ | i := i
  · simp [div_mul_cancel₀ _ hu]
  · simpa [tangentEval_apply, hv] using congrFun hw i

theorem Coord.congr_maximalIdeal_sq {z w : ι → X.Os x} (h : f.Coord x z)
    (he : ∀ i, z i - w i ∈ maximalIdeal _ ^ 2) : f.Coord x w := by
  refine ⟨h.fpAt, (RingHom.formalCoord_iff_surjective_evalPi h.smoothAt.formal
    h.fpAt.essFiniteType (IsLocalRing.residue _)).mpr fun t => ?_⟩
  obtain ⟨v, hv⟩ := h.formal.surjective_evalPi (IsLocalRing.residue _) t
  use v
  funext i
  rw [← hv]
  change v (w i) = v (z i)
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  exact v.apply_eq_zero_of_mem_sq (by rw [ker_residue]; exact he i)

theorem SliceAt.congr {u v : X.Os x} (h : f.SliceAt x D u)
    (he : u - v ∈ maximalIdeal _ ^ 2) : f.SliceAt x D v := by
  obtain hu | ⟨z, hc, hz⟩ := h
  · left
    have e := (residue_eq_zero_iff _).mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) he)
    rw [map_sub, sub_eq_zero] at e
    rw [← isUnit_map_iff (IsLocalRing.residue _), ← e]
    exact hu.map _
  · right
    refine ⟨z, hc.congr_maximalIdeal_sq ?_, hz⟩
    rintro (_ | i)
    · exact he
    · simp

theorem SNCAt.exists_sliceAt {K : Type} [Field K] {g : X ⟶ Sp K} (p : X.pt K)
    (hp : (g.pt p).toRingHom = RingHom.id K)
    (h : g.SNCAt p.support D)
    (hd : Nat.card (active p.support D) < g.rdim p.support) :
    ∃ u, p.evalOs u = 0 ∧ g.SliceAt p.support D u := by
  obtain ⟨z, hc, hz⟩ := h.coord
  obtain ⟨t, ht⟩ := hc.exists_chart
  obtain ⟨v, hv⟩ := ht.coord.surjective_tangentEval (Sum.elim (fun _ => 0) (fun _ => 1))
  let i : Fin (g.rdim p.support - Nat.card (active p.support D)) := ⟨0, by omega⟩
  refine ⟨t i - g.spCoord (p.evalOs (t i)) p.support, ?_, Or.inr
    ⟨z, hc.option_of_tangent v (fun j => congrFun hv (.inl j)) ?_, hz⟩⟩
  · rw [map_sub, ← Scheme.pt.eval_def, eval_spCoord, hp, RingHom.id_apply, sub_self]
  · rw [map_sub, show v (t i) = 1 from congrFun hv (.inr i),
      show v (g.spCoord _ _) = 0 from v.base _, sub_zero]
    exact one_ne_zero

end AlgebraicGeometry.Scheme.Hom
