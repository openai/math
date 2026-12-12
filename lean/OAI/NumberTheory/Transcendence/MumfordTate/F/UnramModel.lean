module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodLevels
public import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.Shared.UnramExt

/-!
# Unramified specialization of sheets

We exploit the étale model on the punctured line also to control inertia,
at no extra geometric cost. The anchor lifts to the integral punctured
line for all sufficiently large primes. Thus evaluations on all anchor
sheets are unramified numbers whenever the model is good.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Curves F L Filter Arith.Local

private lemma line_ext (L : Line ℚ) {S : Type*} [CommRing S]
    {f g : L.R →+* S} (h : f L.t = g L.t) : f = g := by
  let σ := f.comp (algebraMap ℚ L.R)
  let x : Sol σ L.R := ⟨f, fun _ => rfl⟩
  let y : Sol σ L.R := ⟨g, DFunLike.congr_fun (Subsingleton.elim (g.comp _) σ)⟩
  exact congrArg Sol.toRingHom (L.sol_ext (p := x) (q := y) h)

namespace L.Base

variable (B : Base)

lemma ordinary_a : B.Ordinary B.a := by
  rw [Ordinary, isUnit_iff_ne_zero, B.dOver_rat]
  intro h
  apply B.anchor.2
  rw [poles, Finset.mem_coe, B.line.mem_poles]
  change B.line.d.eval₂ (algebraMap ℚ ℂ) (algebraMap ℚ ℂ B.a) = _
  rw [Polynomial.eval₂_at_apply, h, map_zero]

noncomputable def anchorMap : B.line.R →+* ℚ :=
  (B.line.eval (RingHom.id ℚ) B.a ((B.ordinary_iff_line _ _).mp B.ordinary_a)).toRingHom

@[simp] lemma anchorMap_t : B.anchorMap B.line.t = B.a :=
  B.line.eval_t _ _ _

variable {A : Cover B.line}

lemma sheet_mem (s : B.Sheet A) (x : A) :
    s.val x ∈ qbar := by
  show IsIntegral ℚ (s.val.toRingHom x)
  refine IsIntegral.map_of_comp_eq B.anchorMap _ ?_ (.of_finite _ x)
  apply line_ext
  rw [RingHom.comp_apply, anchorMap_t]
  exact s.2.symm

noncomputable def sheetMap (s : B.Sheet A) : A →+* qbar :=
  s.val.toRingHom.codRestrict qbar (B.sheet_mem s)

lemma sheetMap_t (s : B.Sheet A) :
    B.sheetMap s (algebraMap B.line.R A B.line.t) = algebraMap ℚ _ B.a :=
  Subtype.ext s.2

end L.Base

namespace F

lemma norm_padic_le_one_subring {p : ℕ} [Fact p.Prime]
    (O : Subring ℚ) (h : ¬ IsUnit (p : O)) (x : O) :
    ‖((x:ℚ) : ℚ_[p])‖ ≤ 1 := by
  let q := x.val
  apply Padic.norm_rat_le_one
  intro hdvd
  apply h
  have hcoprime : IsCoprime (q.num : O) (q.den : O) := by
    simpa using q.isCoprime_num_den.map (Int.castRingHom O)
  have hd : (p : O) ∣ (q.den : O) := Nat.cast_dvd_cast hdvd
  refine hcoprime.isUnit_of_dvd' (dvd_trans hd ⟨x, Subtype.ext ?_⟩) hd
  simp [q]

/-- The coefficient ring of any good model maps into the local integers. -/
noncomputable def coeffMap {p : ℕ} [Fact p.Prime]
    (O : Subring ℚ) (h : ¬ IsUnit (p : O)) : O →+* ℤ_[p] :=
  ((algebraMap ℚ ℚ_[p]).comp O.subtype).codRestrict (PadicInt.subring p)
    (norm_padic_le_one_subring O h)

def AnchorGood (B : Base) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ z : ℤ_[p], B.Ordinary z ∧ (z : ℚ_[p]) = B.a

lemma eventually_anchorGood (B : Base) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], AnchorGood B p := by
  let d := (B.dOver ℚ).eval B.a
  have hd : d ≠ 0 := IsUnit.ne_zero B.ordinary_a
  filter_upwards [eventually_gt_atTop B.a.den, eventually_gt_atTop d⁻¹.den] with p ha hd'
  intro inst
  let z : ℤ_[p] := ⟨B.a, Padic.norm_rat_le_one (Nat.not_dvd_of_pos_of_lt B.a.den_pos ha)⟩
  let y : ℤ_[p] := ⟨(d⁻¹:ℚ), Padic.norm_rat_le_one (Nat.not_dvd_of_pos_of_lt (Rat.den_pos _) hd')⟩
  refine ⟨z, isUnit_iff_exists_inv.mpr ⟨y, PadicInt.ext ?_⟩, rfl⟩
  change algebraMap ℤ_[p] ℚ_[p] (_ * _) = 1
  rw [map_mul, ← Polynomial.eval_map_apply, B.map_dOver]
  change (B.dOver ℚ_[p]).eval (algebraMap ℚ ℚ_[p] B.a) * algebraMap ℚ ℚ_[p] d⁻¹ = 1
  rw [← B.map_dOver (algebraMap ℚ ℚ_[p]), Polynomial.eval_map_apply, ← map_mul,
    mul_inv_cancel₀ hd, map_one]

variable {B : Base} {p : ℕ} [Fact p.Prime]

lemma AnchorGood.baseMap {O : Subring ℚ} (h : AnchorGood B p) (hO : ¬ IsUnit (p : O)) :
    ∃ f : B.Coord O →+* ℤ_[p],
      (algebraMap ℤ_[p] ℚ_[p]).comp f =
      (algebraMap ℚ ℚ_[p]).comp (B.anchorMap.comp (algebraMap _ _)) := by
  obtain ⟨z, ho, hz⟩ := h
  refine ⟨B.eval (coeffMap O hO) z ho, B.coord_ext (fun r => ?_) ?_⟩
  · simp only [RingHom.comp_apply, Base.eval_algebraMap, algebraMap_coord_algebraMap]
    have : B.anchorMap (algebraMap ℚ _ r.val) = r.val :=
      (B.line.eval _ _ _).commutes _
    rw [this]
    rfl
  · simp only [RingHom.comp_apply, Base.eval_t, algebraMap_coord_t, Base.anchorMap_t]
    exact hz

lemma mem_unram_of_etale {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
    [Module.Finite S R] [Algebra.Etale S R]
    (f : S →+* ℤ_[p]) (s : R →+* Qpbar p)
    (h : ∀ x, s (algebraMap S R x) = algebraMap ℚ_[p] (Qpbar p) (f x)) (x : R) :
    s x ∈ unram p := by
  let O := integers (Qpbar p)
  let a := (algebraMap ℤ_[p] O).comp f
  let := a.toAlgebra
  have hs (y : R) : s y ∈ O := by
    have hi : IsIntegral O (s y) :=
      IsIntegral.map_of_comp_eq a s (RingHom.ext fun z => (h z).symm) (.of_finite _ _)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    exact hz ▸ z.prop
  let r : R →ₐ[S] O :=
    { s.codRestrict O hs with
      commutes' := fun y => Subtype.ext (h y) }
  apply (mem_unram _).mpr
  intro g hg
  let e : O →ₐ[S] O :=
    { MulSemiringAction.toRingHom _ O g with
      commutes' := fun y => Subtype.ext (g.commutes (f y)) }
  have : e.comp r = r :=
    Algebra.FormallyUnramified.ext_of_residue fun y =>
      (IsLocalRing.ResidueField.residue_smul _ g (r y)).trans (mem_inertia.mp hg _)
  exact congrArg Subtype.val (DFunLike.congr_fun this x)

open scoped TensorProduct

lemma mem_unram_of_model {S R L : Type*} [CommRing S] [CommRing R] [CommRing L]
    [Algebra S R] [Module.Finite S R] [Algebra.Etale S R] [Algebra S L]
    (f : S →+* ℤ_[p]) (e : L →+* ℚ_[p]) (s : (L ⊗[S] R) →+* Qpbar p)
    (hf : (algebraMap ℤ_[p] ℚ_[p]).comp f = e.comp (algebraMap _ _))
    (h : ∀ x, s (algebraMap L _ x) = algebraMap ℚ_[p] (Qpbar p) (e x))
    (x : L ⊗[S] R) :
    s x ∈ unram p := by
  let j : R →ₐ[S] L ⊗[S] R := Algebra.TensorProduct.includeRight
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a b =>
    have : a ⊗ₜ[S] b = algebraMap L _ a * j b := by
      change _ = (a ⊗ₜ[S] 1) * ((1 : L) ⊗ₜ[S] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this, map_mul, h]
    refine mul_mem ((unram p).algebraMap_mem _) ?_
    refine mem_unram_of_etale f (s.comp j.toRingHom) (fun y => ?_) b
    change s (j _) = _
    rw [j.commutes, IsScalarTower.algebraMap_apply S L, h]
    congr 1
    exact DFunLike.congr_fun hf.symm _

/-- Evaluation on any anchor sheet of any function on a cover with good
model is unramified, as long as the anchor is ordinary `p`-integrally. -/
lemma GoodModel.sheet_unram {A : Cover B.line}
    (h : GoodModel B A p) (ha : AnchorGood B p) (s : B.Sheet A)
    (ι : qbar →+* Qpbar p) (x : A) :
    ι (B.sheetMap s x) ∈ unram p := by
  obtain ⟨O, ho, R, _, _, _, _, E⟩ := h
  obtain ⟨E⟩ := E
  obtain ⟨f, hf⟩ := ha.baseMap ho
  obtain ⟨x, rfl⟩ := E.surjective x
  let e := (algebraMap ℚ ℚ_[p]).comp B.anchorMap
  let s' := ι.comp ((B.sheetMap s).comp E.toAlgHom.toRingHom)
  refine mem_unram_of_model f e s' hf ?_ x
  change ∀ y, ι (B.sheetMap s (E _)) = _
  simp only [E.commutes]
  suffices (ι.comp ((B.sheetMap s).comp (algebraMap _ _))) =
      (algebraMap ℚ_[p] (Qpbar p)).comp e from DFunLike.congr_fun this
  refine line_ext _ ?_
  simp only [RingHom.comp_apply, Base.sheetMap_t, e, Base.anchorMap_t]
  exact DFunLike.congr_fun (Subsingleton.elim (ι.comp (algebraMap ℚ _))
    ((algebraMap ℚ_[p] (Qpbar p)).comp (algebraMap ℚ _))) _

end F
end OAI.NumberTheory.Transcendence.MumfordTate
