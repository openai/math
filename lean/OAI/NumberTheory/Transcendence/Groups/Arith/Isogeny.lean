module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Hermite
public import OAI.NumberTheory.Transcendence.Groups.Arith.Bounded
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Arithmetic images by isogenies

Lift integral points. They have bounded denominators and their
Galois defects take values in a finite set. Therefore they are fixed
by inertia for all large primes. By Hermite, all the lifts are fixed
by one common open subgroup of GQ. So the defect functions take only
finitely many possibilities and up to finite index lifts are rational
(then even integral).

No connectedness needed.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Filter Arith.Local
open scoped nonZeroDivisors

variable {n : Type} [Fintype n] [DecidableEq n]

section Algebraic

variable (x : GL n qbar)

private def defect (σ : GQ) : GL n qbar :=
  GeneralLinearGroup.map σ.toRingHom x * x⁻¹

private def fixingGL : Subgroup (GK ⊥) where
  carrier := {σ | ∀ i j, σ.val (x i j) = x i j}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} ha hb i j := by
    change a.val (b.val (x i j)) = _
    rw [hb, ha]
  inv_mem' {a} ha i j := (a.val.symm_apply_eq).mpr (ha i j).symm

private lemma isOpen_fixingGL : IsOpen (SetLike.coe (fixingGL x)) := by
  apply Subgroup.isOpen_of_mem_nhds
  change ∀ᶠ σ : GK ⊥ in nhds 1, ∀ i j, σ.val (x i j) = x i j
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (continuous_subtype_val.tendsto (1 : GK ⊥)).eventually (eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (x i j)) (1 : GQ))

private lemma defect_eq (σ τ : GK ⊥) :
    defect x σ.val = defect x τ.val ↔ σ⁻¹ * τ ∈ fixingGL x := by
  rw [defect, defect, mul_left_inj, Units.ext_iff, ← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun j =>
    show σ.val (x i j) = τ.val (x i j) ↔ _ from
      eq_comm.trans σ.val.symm_apply_eq.symm

private lemma norm_defect_lt_one (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    (hx : ∀ i, ‖ι (glEntries x i)‖ ≤ 1)
    (g : GQp p) (hg : g ∈ inertia p) (i j : n) :
    ‖ι ((defect x (resQ ι g)).val i j - (1 : Matrix n n qbar) i j)‖ < 1 := by
  rw [defect, Units.val_mul, ← Matrix.sub_apply,
    ← (show x.val * (x⁻¹).val = 1 from x.val_inv), ← sub_mul, Matrix.mul_apply, map_sum]
  suffices step : ∀ f : n → Qpbar p, (∀ k, ‖f k‖ < 1) → ‖∑ k, f k‖ < 1 by
    apply step
    intro k
    rw [map_mul, norm_mul, Matrix.sub_apply, map_sub]
    change ‖ι (resQ ι g (x i k)) - _‖ * _ < 1
    rw [resQ_apply]
    have h := (mem_inertia_iff_norm.mp hg) (ι (x i k)) (hx (false,i,k))
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hx (true,k,j))) h
  intro f hf
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    ⟨i, Finset.mem_univ i⟩ f
  exact hk.trans_lt (hf k)

variable {X : Type} (a : X → GL n qbar) {s : Set (GL n qbar)}

private lemma finite_fixing [Arith.Hermite] (hs : s.Finite)
    (ha : ∀ x σ, defect (a x) σ ∈ s)
    (d : ℤ⁰) (hd : ∀ x i, IsIntegral ℤ ((d.val : qbar) * glEntries (a x) i)) :
    (Set.range (fun x => fixingGL (a x))).Finite := by
  have hi : ∀ᶠ p : Nat.Primes in cofinite, ∀ (x) (ι : qbar →+* Qpbar p)
      (g : localGal ⊥ ι), g.val ∈ inertia p → resK ⊥ ι g ∈ fixingGL (a x) := by
    have hne : (d.val : qbar) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.prop)
    have H : ∀ᶠ p : Nat.Primes in cofinite, ∀ z ∈ s, ∀ i j (ι : qbar →+* Qpbar p),
        ‖ι (z.val i j - (1 : Matrix n n qbar) i j)‖ < 1 →
          z.val i j - (1 : Matrix n n qbar) i j = 0 := by
      apply hs.eventually_all.mpr
      refine fun z _ => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      generalize (_ - _ : qbar) = e
      by_cases he : e = 0
      · exact Eventually.of_forall fun _ _ _ => he
      filter_upwards [primes_eventually_norm_eq_one.{0}
        (Algebra.IsAlgebraic.isAlgebraic e) he] with p hp ι hi
      exact (hi.ne (hp _ ι)).elim
    filter_upwards [H, primes_eventually_norm_eq_one.{0}
      (Algebra.IsAlgebraic.isAlgebraic _) hne] with p hp hd' x ι g hg
    have hx i : ‖ι (glEntries (a x) i)‖ ≤ 1 := by
      have h := norm_le_one_of_integral ((hd x i).map ι.toIntAlgHom)
      change ‖ι _‖ ≤ _ at h
      rwa [map_mul, norm_mul, hd' _ ι, one_mul] at h
    have hz : defect (a x) (resQ ι g.val) = 1 :=
      Units.ext (Matrix.ext fun i j => sub_eq_zero.mp
        (hp _ (ha _ _) i j ι (norm_defect_lt_one _ p ι hx g.val hg i j)))
    rw [defect, mul_inv_eq_one] at hz
    exact fun i j => congrArg (fun z => z.val i j) hz
  have := hs.to_subtype
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := .mk
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp hi).image (fun p => p.val)).bddAbove
  apply (Arith.Hermite.finite ⊥ b (Nat.card s)).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨isOpen_fixingGL _, ?_, fun p hp ι g hg => ?_⟩
  · exact Nat.card_le_card_of_injective (fun u => ⟨defect (a x) u.out.val, ha _ _⟩) (by
      intro u v h
      have he := (defect_eq _ u.out v.out).mp (congrArg Subtype.val h)
      rw [← Quotient.out_eq u, ← Quotient.out_eq v]
      exact QuotientGroup.eq.mpr he)
  · by_contra h
    exact hp.not_ge (hb ⟨_, fun hi' => h (hi' x ι g hg), rfl⟩)

private lemma finite_defects [Arith.Hermite] (hs : s.Finite)
    (ha : ∀ x σ, defect (a x) σ ∈ s)
    (d : ℤ⁰) (hd : ∀ x i, IsIntegral ℤ ((d.val : qbar) * glEntries (a x) i)) :
    (Set.range (defect ∘ a)).Finite := by
  let S := Set.range (fun x => fixingGL (a x))
  have : Finite S := finite_fixing a hs ha d hd
  let H := ⨅ K : S, K.val
  have ho : IsOpen (SetLike.coe H) := by
    dsimp only [H]
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite (by rintro ⟨_,x,rfl⟩; exact isOpen_fixingGL _)
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := .mk
  have := H.quotient_finite_of_isOpen ho
  have := hs.to_subtype
  let i (σ : GQ) : GK ⊥ := ⟨σ, by rw [GK_bot]; trivial⟩
  let extend (u : GK ⊥ ⧸ H → s) (σ : GQ) := (u (i σ)).val
  refine (Set.finite_range extend).subset ?_
  rintro _ ⟨x,rfl⟩
  have hx : H ≤ fixingGL (a x) := iInf_le (fun K : S => K.val) ⟨_,x,rfl⟩
  refine ⟨fun q => ⟨_, ha x q.out.val⟩, funext fun σ => ?_⟩
  exact (defect_eq _ _ (i σ)).mpr (hx (QuotientGroup.eq.mp (Quotient.out_eq _)))

end Algebraic

variable {G : Subgroup (GL n ℂ)} {Γ : Subgroup G}

public lemma BoundedDenoms.le_qbar (h : BoundedDenoms Γ) :
    Γ ≤ subpoints G qbar := by
  obtain ⟨d, hd⟩ := h
  have dne : (d.val : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.prop)
  intro x hx
  rw [mem_subpoints, isRationalPoint_gl_iff, isRationalPoint_matrix_iff]
  intro i j
  rw [isRationalPoint_iff_mem, ← mul_div_cancel_left₀ (x.val.val i j) dne]
  apply div_mem _ (intCast_mem _ _)
  exact (hd x hx (false,i,j)).tower_top

public lemma BoundedDenoms.vle_of_defects [Arith.Hermite] (h : BoundedDenoms Γ)
    {s : Set (GL n ℂ)} (hs : s.Finite)
    (ha : ∀ x ∈ Γ, ∀ σ, twist σ x.val * x.val⁻¹ ∈ s) :
    VLe Γ (subpoints G ℤ) := by
  suffices hr : VLe Γ (subpoints G ℚ) from
    ((VLe.of_le le_rfl).inf hr).trans ((h.mono inf_le_left).vle inf_le_right)
  let x (u : Γ) := u.val.val
  let j : GL n qbar →* GL n ℂ := GeneralLinearGroup.map (algebraMap qbar ℂ)
  have hj : Function.Injective j := fun _ _ e => Units.ext (Matrix.ext fun i k =>
    (algebraMap qbar ℂ).injective (congrArg (fun z => z.val i k) e))
  choose a ea using show ∀ u, ∃ y, j y = x u from fun u => h.le_qbar u.prop
  obtain ⟨d,hd⟩ := h
  have eq (u : Γ) (σ : Gal(ℂ/ℚ)) :
      j (defect (a u) (galRes σ)) =
      twist σ.toRingEquiv (x u) * (x u)⁻¹ := by
    rw [defect, ← ea, map_mul, map_inv, twist_gl_eq_map]
    congr 1
    exact Units.ext (Matrix.ext fun _ _ => coe_galRes σ _)
  refine VLe.of_finite_range (defect ∘ a)
    (finite_defects a (hs.preimage hj.injOn) ?_ d ?_) ?_
  · rintro u σ
    obtain ⟨σ,rfl⟩ := galRes_surjective σ
    rw [Set.mem_preimage, eq]
    exact ha u.val u.prop _
  · intro u i
    rw [← isIntegral_algebraMap_iff (A := qbar) (B := ℂ), map_mul, map_intCast]
    have H := hd u.val u.prop i
    change IsIntegral ℤ (_ * glEntries (x u) i) at H
    rwa [← ea, glEntries_map] at H
  · intro u v huv
    refine mem_subpoints.mpr (fun σ _ => ?_)
    have he := congrArg j (congrFun huv (galRes (Fixes.rat σ).algEquiv))
    rw [Function.comp_apply, Function.comp_apply, eq, eq] at he
    change twist σ ((x u)⁻¹ * x v) = (x u)⁻¹ * x v
    rw [twist_mul, twist_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      show twist σ (x u) * _ = twist σ (x v) * _ from he, inv_mul_cancel_right]

variable {m : Type} [Fintype m] [DecidableEq m] {H : Subgroup (GL m ℂ)} {f : G →* H}

/-- Integral image under an isogeny, reverse virtual inclusion. -/
public theorem vle_integral_map [Arith.Hermite]
    (hg : DefinedOver ℚ (SetLike.coe G))
    (hh : DefinedOver ℚ (SetLike.coe H))
    (hG : ZClosed (SetLike.coe G)) (hH : ZClosed (SetLike.coe H))
    (hf : Regular f) (hr : RationalOn ℚ (fun x => (f x).val))
    (hs : Function.Surjective f) (hk : Finite f.ker) :
    VLe (subpoints H ℤ) ((subpoints G ℤ).map f) := by
  rw [← Subgroup.map_comap_eq_self_of_surjective hs (subpoints H ℤ)]
  refine VLe.map ((boundedDenoms_comap hg hh hG hH hf hr hs hk).vle_of_defects
    (Set.finite_range (fun x : f.ker => x.val.val)) ?_) _
  intro x hx σ
  have hx' := mem_subpoints.mp (subpoints_int_le H (Subgroup.mem_comap.mp hx))
  let y : G := ⟨_, hg σ (Fixes.rat σ) x.prop⟩
  refine ⟨⟨y * x⁻¹, ?_⟩, rfl⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  apply Subtype.ext
  exact (hr σ (Fixes.rat σ) x.val x.prop y.prop).symm.trans (hx' σ (Fixes.rat σ))

end OAI.NumberTheory.Transcendence.Groups
