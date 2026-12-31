module

public import OAI.NumberTheory.Langlands.CrisAPI
public import OAI.NumberTheory.Langlands.LocalWD.P.Model
public import OAI.NumberTheory.Langlands.LocalWD.Comparison.FrameExists
import OAI.NumberTheory.Langlands.LocalWD.Admissible
import OAI.NumberTheory.Langlands.LocalWD.PhiRing.Unramified
import OAI.NumberTheory.Langlands.PeriodMatrix
import OAI.NumberTheory.Langlands.CommonPower

/-!
# Fixed crystalline periods

In smooth coordinates in a stripped basis, label all crystalline periods
by vectors in the WD space. Labels of Frobenius shifts determine a period,
and Frobenius-fixed periods correspond bijectively to invariant vectors.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.P

open Function WeilDegree Module PhiRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "Fr" => frob (LocalWeil K)

section

variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  {D : WD k (LocalWeil K)} {F : End k V} {l : V →ₗ[k] D}

private def IsInvariant (v : D) : Prop := D.N v = 0 ∧ ∀ w, D.r.ρ w v = v

private structure Compared (F : End k V) (l : V →ₗ[k] D) : Prop where
  semi : Semiconj l (F ^ absResDegree K : End k V) (D.r.ρ Fr⁻¹)
  sep (x y : V) : (∀ i : ℕ, l ((F ^ i) x) = l ((F ^ i) y)) → x = y
  fixed (x : V) : F x = x → IsInvariant (l x)
  lift (v) : IsInvariant v → ∃ x, F x = x ∧ l x = v

private theorem Compared.semisimple [FiniteDimensional k V]
    (h : Compared F l) (hu : IsUnit F) (hs : D.Fss) : F.IsSemisimple := by
  have hd : End.IsSemisimple (D.r.ρ Fr⁻¹) :=
    (D.openKer.semisimple_iff_of_deg_ne_zero (g := Fr⁻¹) (by simp)).mp
      (D.openKer.semisimple_iff.mpr hs)
  rw [← Jordan.semisimple_pow_iff hu (absResDegree_pos K), ← Jordan.ss_eq_self]
  refine LinearMap.ext fun x => h.sep _ _ fun i => ?_
  let g := l.comp (F ^ i)
  have hg : Semiconj g (F ^ absResDegree K : End k V) (D.r.ρ Fr⁻¹) := by
    intro v
    rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add]
    exact h.semi _
  change g _ = _
  rw [Jordan.semiconj_ss g hg, Jordan.ss_eq_self.mpr hd]
  exact (hg x).symm

local notation "Fix" u:max => LinearMap.ker (u - LinearMap.id)

omit [CharZero k] in
private lemma fix_iff (x : V) : x ∈ Fix F ↔ F x = x :=
  (LinearMap.mem_ker).trans sub_eq_zero

private theorem inv_euler (x : Fix (D.eulerPart.ρ Fr)) : IsInvariant x.val.val.val := by
  let y := x.val.val.val
  refine ⟨x.val.val.property, frob_induction (fun w => D.r.ρ w y = y) ?_ ?_ ?_ ?_⟩
  · intro w hw
    exact congrArg Subtype.val (x.val.property ⟨w, (mem_inertia _).mpr hw⟩)
  · exact congrArg (Subtype.val ∘ Subtype.val) ((fix_iff _).mp x.property)
  · intro w v hw hv; rw [map_mul, Module.End.mul_apply, hv, hw]
  · intro w hw
    nth_rw 1 [← hw]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl

private theorem Compared.equiv (h : Compared F l) :
    Nonempty ((Fix F) ≃ₗ[k] Fix (D.eulerPart.ρ Fr)) := by
  have ok (x : Fix F) : IsInvariant (l x.val) := h.fixed _ ((fix_iff _).mp x.property)
  let f : Fix F →ₗ[k] Fix (D.eulerPart.ρ Fr) := {
    toFun x := ⟨⟨⟨l x.val, (ok x).1⟩, fun g => Subtype.ext ((ok x).2 _)⟩,
      (fix_iff _).mpr (Subtype.ext (Subtype.ext ((ok x).2 _)))⟩
    map_add' _ _ := Subtype.ext (Subtype.ext (Subtype.ext (l.map_add _ _)))
    map_smul' _ _ := Subtype.ext (Subtype.ext (Subtype.ext (l.map_smul _ _))) }
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y he => ?_, fun v => ?_⟩⟩
  · have hp (z : Fix F) (i : ℕ) : (F ^ i) z.val = z.val := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', End.mul_apply, ih]; exact (fix_iff _).mp z.property
    exact Subtype.ext (h.sep _ _ fun i => by
      rw [hp, hp]; exact congrArg (Subtype.val ∘ Subtype.val ∘ Subtype.val) he)
  · obtain ⟨x, hx, he⟩ := h.lift _ (inv_euler v)
    exact ⟨⟨x, (fix_iff _).mpr hx⟩, Subtype.ext (Subtype.ext (Subtype.ext he))⟩

end

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
  {j : ClosureHom ℚ_[p] K}
  {m : Type} [Fintype m] [DecidableEq m]
  {X : FRep (QpBar p) (AbsGal K)} {D : WD (QpBar p) (LocalWeil K)}
  (b : Basis m (QpBar p) X)

local notation "kₚ" => QpBar p
local notation "iGal" => j.galMap.toMonoidHom

private def column :
    PT ℚ_[p] kₚ X (BSt p) ≃ₗ[kₚ] Matrix m Unit (A p) :=
  ((PT.coords b).restrictScalars kₚ).trans {
    toFun x := Matrix.of fun i _ => x i
    invFun U := U.col ()
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

variable [PeriodRingFacts] (hj : Isometry j.base)

section

variable (z : PT ℚ_[p] (QpBar p) X (BSt p))

private lemma mem_dSt : z ∈ X.DSt iGal ↔ ∀ g, (model hj).act b g (column b z) = column b z := by
  refine Iff.trans ?_ (X.mem_periods_col_iff (BSt.rep iGal) b (M := column b z))
  change _ ↔ ∀ _ : Unit, (PT.coords b).symm (PT.coords b z) ∈ X.DSt iGal
  simp

omit [DecidableEq m]

private lemma stPhi_col :
    column b (PT.stPhi p kₚ X z) = (column b z).map (model hj).φ :=
  Matrix.ext fun i _ => PT.coords_map_right b _ z i

private lemma stMon_col :
    column b (PT.stMon p kₚ X z) = (column b z).map (model hj).d :=
  Matrix.ext fun i _ => PT.coords_map_right b _ z i

end

private def incl : X.DCris iGal →ₗ[kₚ] Matrix m Unit (A p) :=
  (column b).toLinearMap.comp ((X.DSt iGal).subtype.comp (X.DCrisToSt iGal))

omit [LocalFld K] [IsUltrametricDist K] [DecidableEq m] in
private lemma injective_incl : Injective (incl (j := j) b) :=
  (column b).injective.comp (Subtype.val_injective.comp (X.DCrisToSt_injective _))

section

variable (x : X.DCris j.galMap.toMonoidHom)

private lemma act_incl (g) : (model hj).act b g (incl b x) = incl b x :=
  (mem_dSt b hj _).mp (X.DCrisToSt iGal x).property g

private lemma period_incl : (model hj).IsPeriod b (incl b x) :=
  .of_forall (act_incl b hj x)

omit [DecidableEq m]

private lemma diff_incl : (incl b x).map (model hj).d = 0 := by
  have e := congrArg Subtype.val ((X.DCrisToSt_exact iGal _).mpr ⟨x, rfl⟩)
  have e' : PT.stMon _ _ _ (X.DCrisToSt iGal x).val = 0 := e
  exact (stMon_col b hj (X.DCrisToSt iGal x).val).symm.trans (by rw [e', map_zero])

private lemma phi_incl : (incl b x).map (model hj).φ =
    incl b (X.DCrisPhi iGal x) := by
  have e := congrArg Subtype.val (X.DStPhi_DCrisToSt iGal x)
  have e' : PT.stPhi _ _ _ (X.DCrisToSt iGal x).val =
      (X.DCrisToSt iGal (X.DCrisPhi iGal x)).val := e
  exact (stPhi_col b hj (X.DCrisToSt iGal x).val).symm.trans (congrArg (column b) e')

private lemma shift_incl (i : ℕ) : (incl b x).map ⇑((model hj).φ ^ i) =
    incl b ((X.DCrisPhi iGal ^ i) x) := by
  induction i with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ i ih => rw [pow_succ', ← PhiRing.map_map, ih, phi_incl, pow_succ', End.mul_apply]

end

private lemma exists_cris (U : Matrix m Unit (A p))
    (ha : ∀ g, (model hj).act b g U = U) (hd : U.map (model hj).d = 0) :
    ∃ x : X.DCris iGal, incl b x = U := by
  obtain ⟨z, rfl⟩ := (column b).surjective U
  let y : X.DSt iGal := ⟨z, (mem_dSt b hj z).mpr ha⟩
  have hy : X.DStN iGal y = 0 := by
    apply Subtype.ext
    change PT.stMon _ _ _ z = 0
    apply (column b).injective
    rw [map_zero]
    exact (stMon_col b hj z).trans hd
  obtain ⟨x, e⟩ := (X.DCrisToSt_exact iGal y).mp hy
  exact ⟨x, congrArg (column b) (congrArg Subtype.val e)⟩

private lemma weil_incl (x : X.DCris iGal) :
    (model hj).weil b Fr⁻¹ (incl b x) =
      incl b ((X.DCrisPhi iGal ^ absResDegree K) x) := by
  rw [← shift_incl b hj]
  nth_rw 2 [← act_incl b hj x (LocalWeil.toGalois K Fr⁻¹)]
  rw [PhiRing.act_eq, PhiRing.map_map,
    show weight Fr⁻¹ = -(absResDegree K : ℤ) by simp [weight],
    zpow_neg, zpow_natCast, mul_inv_cancel]
  rfl

private lemma compared (hf : (model hj).comparison.HasFrame X D) :
    ∃ l : X.DCris iGal →ₗ[kₚ] D, Compared (X.DCrisPhi iGal) l := by
  let b := finBasis kₚ X
  obtain ⟨c⟩ := aligned_basis b hf
  obtain ⟨_, _, g⟩ := specializes_of_frame b c hf
  obtain ⟨F, e, Y, h, s⟩ := g.exists_frob
  obtain ⟨l, hl⟩ := h.exists_labels c
  refine ⟨l.comp (incl b), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      ← hl.weil_label s.toSpecializes (period_incl b hj x), weil_incl]
  · intro x y eq
    refine injective_incl b (hl.eq_of_labels (period_incl b hj x)
      (period_incl b hj y) fun i => ?_)
    rw [shift_incl, shift_incl]
    exact eq i
  · intro x hx
    have p := period_incl b hj x
    have f := phi_incl b hj x
    rw [hx] at f
    exact ⟨(hl.fixed_diff_iff s.toSpecializes p f).mp (diff_incl b hj x),
      (hl.fixed_galois_iff s.toSpecializes p f).mp (act_incl b hj x)⟩
  · intro v hv
    obtain ⟨U, p, f, rfl⟩ := hl.exists_fixed s (absResDegree_pos K)
      (show (F ^ absResDegree K) v = v by rw [e]; exact hv.2 _)
    obtain ⟨x, rfl⟩ := exists_cris b hj U
      ((hl.fixed_galois_iff s.toSpecializes p f).mpr hv.2)
      ((hl.fixed_diff_iff s.toSpecializes p f).mpr hv.1)
    exact ⟨x, injective_incl b ((phi_incl b hj x).symm.trans f), rfl⟩

public theorem crisAt [LocalWDData] (hf : (model hj).comparison.HasFrame X X.localWD) :
    LocalWDCrisAt K p X j where
  fixed := by
    obtain ⟨_, h⟩ := compared hj hf
    obtain ⟨e⟩ := h.equiv
    exact ⟨(X.DCrisFixedEquiv iGal).trans e⟩
  semisimple hs := by
    have := X.finiteDCris (i := iGal) (gal_open hj).isOpen_range
    obtain ⟨_, h⟩ := compared hj hf
    exact h.semisimple ((End.isUnit_iff _).mpr (X.DCrisPhi_bijective iGal)) hs
  unramified := unramified_iff hj hf
  of_matrix b Y hu hy M hm := by
    obtain ⟨h, c, e⟩ := detect hj b Y hf hu hy
    exact ⟨h, c, e M hm⟩

end OAI.NumberTheory.Langlands.LocalWD.P
