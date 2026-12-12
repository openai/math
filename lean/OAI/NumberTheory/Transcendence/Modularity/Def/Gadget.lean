module

public import OAI.NumberTheory.Transcendence.Modularity.Def.Spec
public import OAI.NumberTheory.Transcendence.Modularity.CNL.PS
public import OAI.NumberTheory.Transcendence.Modularity.TesterLocal
import OAI.NumberTheory.Transcendence.Modularity.Galois.Recover
import OAI.NumberTheory.Transcendence.Modularity.CNL.Coeff

/-!
# Tester framing gadget

Here is how we package the target of a surjection from our fixed ring.
* `Gadget`: strict compact Noetherian local algebra, with a global lift,
  local frames, and scalar parameters (the last are for unramified
  twists, and needed only for odd p).
* Our desired targets as in `Handles` are power series rings over tester
  algebras. We give them a gadget structure. The global lift is by
  interpolation (we have the tools for recovering a representation from
  traces), then a formal change of global frame in 3 directions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Filter Topology IsLocalRing Matrix
open scoped Classical

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

variable {p : Nat.Primes} {ρ : Res p} {F : CoeffField p} {S Q : Finset Nat.Primes}
variable {P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop}
variable {B : CNL (integers F)}

/-- A point specialization only tests traces, not actual matrices. -/
def Special (ρ : Res p) (S Q : Finset Nat.Primes)
    (P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop)
    (x : GR GQ B) (φ : B →ₐ[integers F] OBar p) : Prop :=
  ∃ r, Point ρ S Q P r ∧ ∀ g, φ (x.tr g) = r.tr g

structure Gadget (ρ : Res p) (S Q : Finset Nat.Primes)
    (P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop) (B : CNL (integers F)) where
  strict : B.Strict
  x : GR GQ B
  continuous : Continuous x
  reduce : x.map strict.aug.toRingHom = ρ.map (algebraMap _ (res F))
  frame (s : S) : GL (Fin 2) B
  red_frame (s) : GeneralLinearGroup.map strict.aug.toRingHom (frame s) = 1
  scalar (s : S) : B
  red_scalar (s) : strict.aug (scalar s) = 1
  detect (D : CNL (integers F)) (f g : B →ₐ[integers F] D) :
    x.map f.toRingHom = x.map g.toRingHom →
    (∀ s i j, f (frame s i j) = g (frame s i j)) →
    (p.val ≠ 2 → ∀ s, f (scalar s) = g (scalar s)) → f = g
  separate (a b : B) : (∀ φ, Special ρ S Q P x φ → φ a = φ b) → a = b

/-- Compatible reduction after evaluating. -/
lemma reduce_eval (h : B.Strict) (φ : B →ₐ[integers F] OBar p) (a : B) :
    algebraMap (res F) (kBar p) (h.aug a) = residue _ (φ a) := by
  obtain ⟨b, hb⟩ := h a
  have e₁ := (h.aug_eq_zero _).mpr hb
  have e₂ := (residue_eq_zero_iff _).mpr
    (show φ (a - algebraMap _ _ b) ∈ maximalIdeal (OBar p) from
      fun hu => hb ((CNL.isLocalHom_OBar φ).map_nonunit _ hu))
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at e₁
  rw [map_sub, AlgHom.commutes, map_sub, sub_eq_zero] at e₂
  rw [e₁, e₂]
  exact ResidueField.algebraMap_residue b

variable [FiniteDimensional ℚ_[p] F]

structure Core (ρ : Res p) (S Q : Finset Nat.Primes)
    (P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop) (B : CNL (integers F)) where
  strict : B.Strict
  x : GR GQ B
  continuous : Continuous x
  reduce : x.map strict.aug.toRingHom = ρ.map (algebraMap _ (res F))
  irr : x.AbsIrr
  torsionFree : Module.IsTorsionFree (integers F) B
  detect (D : CNL (integers F)) (f g : B →ₐ[integers F] D) :
    (∀ h, f (x.tr h) = g (x.tr h)) →
    (∀ h, f (x.det h).val = g (x.det h).val) → f = g
  separate (a b : B) : (∀ φ, Special ρ S Q P x φ → φ a = φ b) → a = b

section
variable (F) {I : Type} [Finite I] [Nonempty I]
variable {r : I → GR GQ (OBar p)} (hr : ∀ i, Point ρ S Q P (r i))

include hr in
abbrev testerCNL : CNL (integers F) :=
  haveI := tester.isLocalRing (integers F) (fun i => (hr i).reduce)
  haveI := tester.finite (integers F) (fun i => (hr i).continuous)
  haveI := IsNoetherianRing.of_finite (integers F) (tester (integers F) r)
  haveI := tester.compactSpace (integers F) (fun i => (hr i).continuous)
  haveI : IsTopologicalRing (tester (integers F) r) :=
    inferInstanceAs (IsTopologicalRing (tester (integers F) r).toSubring)
  CNL.of _ (tester (integers F) r)

lemma testerCore (hc : ρ.Good) :
    ∃ c : Core ρ S Q P (testerCNL F hr),
      ∀ q, c.x.gap q = tester.gap (integers F) r q := by
  let T := testerCNL F hr
  let eval : I → T →ₐ[integers F] OBar p := tester.eval (integers F) r
  let t : GQ → T := tester.tr (integers F) r
  let d : GQ → T := tester.det (integers F) r
  have red i := (hr i).reduce
  have := T.isLocalRing
  have := T.isTopologicalRing
  have st : T.Strict := by
    have := tester.isLocalHom (integers F) (r := r)
    exact CNL.strict_iff.mpr ⟨(algebraMap (res F) (ResidueField T)).injective, tester.residue_surj _ red⟩
  have := CNL.isLocalHom st.aug.toRingHom
  have he : st.aug.toRingHom ∘ t = (ρ.map (algebraMap _ (res F))).tr := by
    funext g
    rw [GR.tr_map]
    let i : I := Classical.ofNonempty
    apply (algebraMap (res F) (kBar p)).injective
    change algebraMap (res F) (kBar p) (st.aug (t g)) = _
    rw [reduce_eval st (eval i), ← IsScalarTower.algebraMap_apply]
    exact tester.residue_tr red ..
  obtain ⟨u, hu⟩ := Recover.exists_handles _ hc.absIrr hc.conj_ne_one
  have hv : u.Valid t d := Recover.Valid.of_family
    (fun i => (eval i).toRingHom)
    (fun _ h => Subtype.ext (funext h))
    (fun i => u.valid _ (hr i).odd)
  obtain ⟨x, ht, hd, hx⟩ := hv.exists_lift (hu.map _) st.aug.toRingHom he
  have hir : x.AbsIrr := by
    rw [← x.absIrr_map st.aug.toRingHom, hx]
    exact hc.absIrr.map _
  have c : Continuous x := by
    refine hir.continuous_of_tr ?_
    rw [ht]
    exact tester.continuous_tr _ _ (fun i => (hr i).continuous)
  have tf : Module.IsTorsionFree (integers F) (tester (integers F) r) := inferInstance
  refine ⟨⟨st, x, c, hx, hir, tf, ?_, ?_⟩, ?_⟩
  · intro D f g ht' hd'
    simp_rw [ht] at ht'
    simp_rw [hd] at hd'
    apply AlgHom.ext
    exact fun z => tester.induction _ _ z
      (fun a => (f.commutes a).trans (g.commutes a).symm) ht' hd'
      (fun a b ha hb => by rw [map_add, map_add, ha, hb])
      (fun a b ha hb => by rw [map_mul, map_mul, ha, hb])
  · exact fun a b e => Subtype.ext (funext fun i =>
      e (eval i) ⟨_, hr i, fun _ => by rw [ht]; rfl⟩)
  · intro q
    change x.gap q = _
    rw [GR.gap, ht, ← map_inv, hd]
    refine Subtype.ext (funext fun i => ?_)
    change (_ : OBar p) = (r i).gap q
    rw [GR.gap, ← map_inv]
    rfl

end

section

omit [FiniteDimensional ℚ_[p] F] in
private lemma exists_GL (h : B.Strict)
    (a : Fin 2 → Fin 2 → B) (ha : ∀ i j, a i j ∈ maximalIdeal B) :
    ∃ U : GL (Fin 2) B, GeneralLinearGroup.map h.aug.toRingHom U = 1 ∧
      ∀ i j, U i j = a i j + if i = j then 1 else 0 := by
  let m := Matrix.of a + (1 : Matrix (Fin 2) (Fin 2) B)
  have e : h.aug.toRingHom.mapMatrix m = 1 := by
    rw [show m = _ + 1 from rfl, map_add, map_one, add_eq_right]
    exact Matrix.ext fun i j => (h.aug_eq_zero _).mpr (ha i j)
  have u : IsUnit m := by
    rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit,
      ← h.residue_aug, Ne, _root_.map_eq_zero, ← AlgHom.coe_toRingHom, RingHom.map_det]
    change (h.aug.toRingHom.mapMatrix m).det ≠ 0
    rw [e, det_one]
    exact one_ne_zero
  exact ⟨u.unit, Units.ext e, fun i j => by change m i j = _; simp [m, Matrix.one_apply]⟩

-- Rigidity of the global frame
private lemma rigid {A : Type} [CommRing A] {r : GR GQ A} (hr : r.AbsIrr)
    (U V : GL (Fin 2) A) (u : U 0 0 = 1) (v : V 0 0 = 1)
    (h : r.change U = r.change V) : U = V := by
  let W := V⁻¹ * U
  have hc (g) : W * r g = r g * W := by
    have := DFunLike.congr_fun h g
    rw [GR.change_apply, GR.change_apply] at this
    unfold W
    rw [mul_assoc, (eq_mul_inv_iff_mul_eq.mp this.symm).symm]
    group
  obtain ⟨a, ha⟩ := hr.schur W.val (fun g => congrArg Units.val (hc g))
  have e : U.val = a • V.val := by
    rw [show U = V * W from (mul_inv_cancel_left ..).symm, Units.val_mul,
      ← ha, scalar_apply]
    ext; rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have : a = 1 := by rw [e, Matrix.smul_apply, v, smul_eq_mul, mul_one] at u; exact u
  rw [this, one_smul] at e
  exact Units.ext e

omit [FiniteDimensional ℚ_[p] F] in
private lemma decouple (c : Core ρ S Q P B) (A D : CNL (integers F))
    (i : B →ₐ[integers F] A) (f g : A →ₐ[integers F] D)
    (U : GL (Fin 2) A) (hU : U 0 0 = 1)
    (h : ((c.x.map i.toRingHom).change U).map f.toRingHom =
      ((c.x.map i.toRingHom).change U).map g.toRingHom) :
    (∀ a, f (i a) = g (i a)) ∧ (∀ a b, f (U a b) = g (U a b)) := by
  have he : f.comp i = g.comp i := by
    apply c.detect
    · intro k
      have ht := congrArg (·.tr k) h
      simp only [GR.tr_map, GR.tr_change] at ht
      exact ht
    · intro k
      have hd := congrArg (fun r => (r.det k).val) h
      simp only [GR.det_map, GR.det_change] at hd
      exact hd
  refine ⟨DFunLike.congr_fun he, fun a b => ?_⟩
  rw [GR.map_change, GR.map_change, GR.map_map, GR.map_map] at h
  change (c.x.map (f.comp i).toRingHom).change _ =
    (c.x.map (g.comp i).toRingHom).change _ at h
  rw [he] at h
  refine congrArg (fun u : GL (Fin 2) D => u a b) (rigid (c.irr.map _) _ _ ?_ ?_ h)
  · change f (U 0 0) = _
    rw [hU, map_one]
  · change g (U 0 0) = _
    rw [hU, map_one]

/-- Number of frame parameters. -/
def frames (p : Nat.Primes) (S : Finset Nat.Primes) : ℕ :=
  3 + (4 * S.card + if p.val = 2 then 0 else S.card)

private abbrev Labels (p : Nat.Primes) (S : Finset Nat.Primes) :=
  {i : Fin 2 × Fin 2 // i ≠ (0, 0)} ⊕ ((Fin 2 × Fin 2) × S) ⊕ {_s : S // p.val ≠ 2}

private theorem labels_card : Fintype.card (Labels p S) = frames p S := by
  by_cases h : p.val = 2 <;> simp [Labels, frames, h]

variable {σ : Type} [Finite σ]

private lemma raise_separate (c : Core ρ S Q P B) (U : GL (Fin 2) (B.ps σ))
    (a b : B.ps σ)
    (h : ∀ φ, Special ρ S Q P ((c.x.map C).change U) φ → φ a = φ b) :
    a = b := by
  rw [← sub_eq_zero]
  have := c.torsionFree
  refine CNL.separatedPS_of_torsionFree B _ (fun f => ?_)
  rw [map_sub, sub_eq_zero]
  refine c.separate _ _ ?_
  rintro g ⟨r, hr, e⟩
  refine h (g.comp (f.restrictScalars _)) ⟨r, hr, fun k => ?_⟩
  rw [GR.tr_change, GR.tr_map]
  have he : f (C (c.x.tr k)) = c.x.tr k := by
    simpa [CNL.algebraMap_ps_apply] using f.commutes (c.x.tr k)
  change g (f _) = _
  rw [he, e]

private lemma raiseGadget (c : Core ρ S Q P B) (e : Labels p S ≃ σ) :
    ∃ G : Gadget ρ S Q P (B.ps σ), ∀ q, G.x.gap q = C (c.x.gap q) := by
  have h := c.strict.ps σ
  let t (i j : Fin 2) : B.ps σ :=
    if h : (i, j) ≠ (0, 0) then X (e (.inl ⟨_, h⟩)) else 0
  obtain ⟨U, rU, hU⟩ := exists_GL h t (by
    intro i j; unfold t; split
    · exact CNL.X_mem _
    · exact zero_mem _)
  choose V rV hV using fun s : S => exists_GL h
    (fun i j => X (e (.inr (.inl ((i, j), s))))) (fun _ _ => CNL.X_mem _)
  let scalar (s : S) : B.ps σ :=
    if h : p.val ≠ 2 then 1 + X (e (.inr (.inr ⟨s, h⟩))) else 1
  let i : B →ₐ[integers F] B.ps σ := CNL.inclPS ..
  have hi (a) : i a = C a := CNL.inclPS_apply ..
  have := (B.ps σ).isNoetherianRing
  have := (B.ps σ).compact
  have hc : Continuous ⇑(C (σ := σ) (R := B)) := CNL.continuous C
  have ih : i.toRingHom = C := RingHom.ext hi
  refine ⟨⟨h, (c.x.map C).change U, GR.continuous_change
    (GR.continuous_map c.continuous hc) U, ?_, V, rV, scalar, ?_, ?_,
    raise_separate c U⟩, fun q => (GR.gap_change ..).trans (GR.gap_map ..)⟩
  · rw [GR.map_change, rU, GR.change_one, ← ih, ← c.reduce]
    exact GR.ext fun _ _ _ => (c.strict.aug_unique (h.aug.comp i) _).symm
  · intro s
    unfold scalar
    split
    · rw [map_add, map_one, add_eq_left, h.aug_eq_zero]
      exact CNL.X_mem _
    · exact map_one _
  · intro D f g eq hv hs
    rw [← ih] at eq
    obtain ⟨hf, hg⟩ := decouple c _ _ i f g U (by simp [hU, t]) eq
    refine CNL.ps_ext f g (fun a => by rw [← hi, hf]) ?_
    refine e.surjective.forall.mpr ?_
    rintro (⟨⟨a, b⟩, ha⟩ | ⟨⟨a, b⟩, s⟩ | ⟨s, hp⟩)
    · specialize hg a b
      rw [hU] at hg
      unfold t at hg
      rw [dite_eq_left ha] at hg
      simpa [apply_ite f, apply_ite g] using hg
    · simpa [hV, apply_ite f, apply_ite g] using hv s a b
    · simpa [scalar, hp] using hs hp s

end

lemma handles_of_gadget (hc : ρ.Good) (R : CNL (integers F)) (gap : Nat.Primes → R)
    (h : ∀ (B : CNL (integers F)) (G : Gadget ρ S Q P B),
      ∃ f : R →ₐ[integers F] B, Function.Surjective f ∧
        ∀ q ∈ S, q ≠ p → f (gap q) = G.x.gap q) :
    Handles ρ S Q P R gap (frames p S) := by
  intro I _ _ r hr
  obtain ⟨c, hc'⟩ := testerCore F hr hc
  obtain ⟨G, hG⟩ := raiseGadget c (Fintype.equivFinOfCardEq labels_card)
  obtain ⟨f, hf, hf'⟩ := h _ G
  exact ⟨f, hf, fun q hq hp => (hf' q hq hp).trans ((hG q).trans (congrArg _ (hc' q)))⟩

namespace Gadget
variable (G : Gadget ρ S Q P B)

omit [FiniteDimensional ℚ_[p] F] in
lemma red_eval (φ : B →ₐ[integers F] OBar p) :
    (G.x.map φ.toRingHom).reduceBar = ρ.toBar := by
  refine GR.ext fun k i j => ?_
  have e : G.strict.aug (G.x k i j) = algebraMap _ (res F) (ρ k i j) :=
    congrArg (fun r => r k i j) G.reduce
  change residue _ (φ _) = algebraMap (ZMod p) (kBar p) _
  rw [← reduce_eval G.strict, e, ← IsScalarTower.algebraMap_apply]

omit [FiniteDimensional ℚ_[p] F] in
lemma point (hc : ρ.Good) {φ : B →ₐ[integers F] OBar p}
    (h : Special ρ S Q P G.x φ) :
    ∃ r, Point ρ S Q P r ∧ ∃ U, G.x.map φ.toRingHom = r.change U ∧
      GeneralLinearGroup.map (residue _) U = 1 := by
  obtain ⟨r, hr, he⟩ := h
  have irr : r.AbsIrr := (r.absIrr_map (residue _)).mp <| by
    change r.reduceBar.AbsIrr
    rw [hr.reduce]
    exact hc.absIrr.map _
  have red := hr.reduce.trans (G.red_eval φ).symm
  have tr : r.tr = (G.x.map φ.toRingHom).tr :=
    funext fun _ => (he _).symm.trans (GR.tr_map ..).symm
  obtain ⟨U, hu, hu'⟩ := irr.exists_strict tr (residue _) red
  exact ⟨r, hr, U, hu.symm, hu'⟩

omit [FiniteDimensional ℚ_[p] F] in
lemma away (hc : ρ.Good) (s : Nat.Primes) (hs : s ∉ S) (hs' : s ∉ Q) :
    (G.x.loc s).Unram := by
  intro g hg
  refine Units.ext (Matrix.ext fun i j => G.separate _ _ fun φ h => ?_)
  obtain ⟨r, hr, U, he, -⟩ := G.point hc h
  have e : GeneralLinearGroup.map φ.toRingHom (G.x.loc s g) =
      GeneralLinearGroup.map φ.toRingHom 1 := by
    rw [map_one]
    change (G.x.map _).loc s g = 1
    rw [he, GR.loc_change]
    exact (hr.unram _ hs hs').change U g hg
  exact congrArg (fun M => M i j) e

end Gadget

end OAI.NumberTheory.Transcendence.Modularity.Def
