module

import OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot

public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseFade

/-!
# Integral frames by lifting primary symbols

In local coefficients, choose pivot coordinates for the primary
symbol space of the residue field. In characteristic zero after local
specialization to OBar then to ℂ:

* the same coordinates detect clean symbols, by normalization,
  reduction to primary symbols, and descent to the smaller residue field;
* the dual basis sheets can be taken over the original local ring,
  even simultaneously for finitely many specializations,
  by clean lifting and a determinant-unit argument.

Thus dimensions agree. Gives signed counting identities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

open Arith Arith.Local GLAd
open scoped CScalar


open IsLocalRing

variable {m i : ℕ} {J : Type} {p : Primes} {ρ : Res p} {s : Signs}


/-- A list of coordinates detects sheets in a submodule. -/
def Cuts {R I : Type} [CommRing R]
    (d : I → Coord m J) (M : Submodule R (Sheet m J R)) : Prop :=
  ∀ x ∈ M, (∀ j, (d j).get x = 0) → x = 0

variable {I : Type}

section Descent

variable {k l : Type} [Field k] [Field l]
variable {t : Test k GLAd}

theorem Cuts.band_extend (ht : Signed p t s) {hk : t.H ≤ K}
    {d : I → Coord m t.IX}
    {cs : ℤ_[p] →+* k} {cs' : ℤ_[p] →+* l}
    (hc : Cuts d (band ρ s m i cs t hk))
    (hp' : (p.val : l) = 0) (f : k →+* l) :
    Cuts d (band ρ s m i cs' (t.map f) hk) := by
  let := f.toAlgebra
  have hp : (p.val : k) = 0 := f.injective (by rw [map_natCast,hp',map_zero])
  intro x hx hz
  apply coord_ext
  intro v
  rw [map_zero]
  by_contra hv
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero k hv
  let w : Strip m t.IX l →ₗ[k] Strip m t.IX k := (g.compLeft t.IX).compLeft _
  have hy : w ∘ x ∈ band ρ s m i cs t hk := by
    refine ⟨⟨hx.1.1.map w, ?_⟩,map_primary _ w hx.2⟩
    intro a b h
    have hd := ht.tidy (h⁻¹).prop
    rw [Function.comp_apply,hx.1.2,
        ww_Kp _ _ _ cs' (t.map f) hk (n := 2) (by simp [hp']) (g := h⁻¹) hd,
        ww_Kp _ _ _ cs t hk (n := 2) (by simp [hp]) (g := h⁻¹) hd]
    funext r c
    change g ((t.map f).cotest h⁻¹ _ c) = t.cotest h⁻¹ _ c
    rw [Test.cotest_inv_apply, Test.cotest_inv_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact g.map_smul (t.ρ h j c) _
  have y0 := hc _ hy (fun j => show g ((d j).get x) = 0 by rw [hz,map_zero])
  exact hg (show v.get (w ∘ x) = 0 from by rw [y0,map_zero])

end Descent

variable {R : Type} [CommRing R]

abbrev modBand [IsLocalRing R]
    (ρ : Res p) (s : Signs) (m i) (cs : ℤ_[p] →+* R) (t : Test R GLAd) (hk : t.H ≤ K) :=
  band ρ s m i ((residue R).comp cs) (t.map (residue R)) hk

variable [Packets] (E : EichlerMap p m i)

theorem Cuts.bar [GLq.Hecke] {t : Test (OBar p) GLAd} (ht : Signed p t s) (h : Tuned ρ s)
    {hk : t.H ≤ K} {d : I → Coord m t.IX}
    (hc : Cuts d (modBand ρ s m i (algebraMap _ _) t hk)) :
    Cuts d (clean E ρ s (t.map (oToC p))) := by
  intro x hx hz
  by_contra hn
  obtain ⟨a,-,y,ey,k,hk1⟩ := normalize_sheet (hk := hk) (clean_le E hx) hn
  have hy : changeBy (oToC p) y ∈ clean E ρ s (t.map (oToC p)) :=
    ey.symm ▸ Submodule.smul_mem _ a hx
  have hp : (p.val : kBar p)^1 = 0 := by rw [pow_one]; exact CharP.cast_eq_zero _ _
  have hz' := hc _ (reduce E ht h hy hp (residue _)) (fun j => by
    have e : (d j).get y = 0 := by
      apply oToC_injective p
      rw [← Coord.get_map,ey,map_smul,hz,smul_zero,map_zero]
    rw [Coord.get_map,e,map_zero])
  have := congrArg k.get hz'
  rw [Coord.get_map,hk1,map_one,map_zero] at this
  exact one_ne_zero this

variable {t : Test R GLAd} {cs : ℤ_[p] →+* R} {hk : t.H ≤ K}

theorem Cuts.specialize [GLq.Hecke] [IsLocalRing R] (ht : Signed p t s) (h : Tuned ρ s)
    {d : I → Coord m t.IX}
    (hc : Cuts d (modBand ρ s m i cs t hk))
    (f : R →+* OBar p) [IsLocalHom f] :
    Cuts d (clean E ρ s (t.map ((oToC p).comp f))) := by
  apply Cuts.bar E (hk := hk) (ht.map f) h
  change Cuts d (band ρ s m i _ (t.map ((residue _).comp f)) hk)
  rw [← ResidueField.map_comp_residue]
  exact Cuts.band_extend (ht.map (residue R)) hc (CharP.cast_eq_zero (kBar p) p)
    (ResidueField.map f)

/-- A criterion for a family of sheets to be a basis. -/
structure SheetBasis [DecidableEq I] (d : I → Coord m J) (v : I → Sheet m J R)
    (M : Submodule R (Sheet m J R)) : Prop where
  mem (j) : v j ∈ M
  cuts : Cuts d M
  get (a b : I) : (d a).get (v b) = if a = b then 1 else 0

namespace SheetBasis
omit [Packets]

variable [Fintype I] [DecidableEq I] {d : I → Coord m J} {v : I → Sheet m J R}
  {M : Submodule R (Sheet m J R)} (h : SheetBasis d v M)

def tests (d : I → Coord m J) (M : Submodule R (Sheet m J R)) :
    M →ₗ[R] (I → R) :=
  LinearMap.pi fun j => (d j).get.comp M.subtype

include h

theorem bijective_tests : Function.Bijective (tests d M) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (h.cuts _ x.prop (fun j => congrFun hx j))
  · intro w
    refine ⟨⟨∑ j, w j • v j, M.sum_mem (fun j _ => M.smul_mem _ (h.mem j))⟩, ?_⟩
    funext a
    change (d a).get (∑ j, w j • v j) = w a
    simp [h.get]

def basis : Module.Basis I R M :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ h.bijective_tests)

theorem basis_rev (x : M) (j) :
    h.basis.repr x j = (d j).get x.val := by
  rw [← Module.Basis.equivFun_apply,basis,Module.Basis.equivFun_ofEquivFun]
  rfl

theorem basis_val (j) : (h.basis j).val = v j := by
  suffices h.basis j = ⟨v j, h.mem j⟩ by rw [this]
  refine h.basis.ext_elem (fun a => ?_)
  rw [Module.Basis.repr_self_apply,basis_rev,h.get]
  simp only [eq_comm]

end SheetBasis

omit [Packets] in
theorem exists_sheetBasis {k : Type} [Field k] (M : Submodule k (Sheet m J k))
    [Module.Finite k M] :
    ∃ (d : Fin (Module.finrank k M) → Coord m J), ∃ v, SheetBasis d v M := by
  have hj : Function.Injective (SheetBasis.tests id M) :=
    fun _ _ e => Subtype.ext (coord_ext (congrFun e))
  obtain ⟨b,hb⟩ := Gauge.exists_pivot (Module.finBasis k M) hj
  choose d hd using hb
  have hr (x : M) (j) : b.repr x j = (d j).get x.val := (hd j x).symm
  refine ⟨d,fun j => (b j).val, fun j => (b j).prop, ?_, ?_⟩
  · intro x hx h
    have : (⟨x,hx⟩ : M) = 0 := b.ext_elem fun j => by
      rw [hr,h,map_zero,Finsupp.zero_apply]
    exact congrArg Subtype.val this
  intro a j
  rw [← hr,Module.Basis.repr_self_apply]
  simp only [eq_comm]

variable [IsLocalRing R] [GLq.Hecke] [FrobeniusDensity] [SymbolLifting]

variable {A : Type} [Finite A]

theorem frame_with (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s)
    [Fintype I] [DecidableEq I] {d : I → Coord m t.IX} {v}
    (hv : SheetBasis d v (modBand ρ s m i cs t hk))
    (j : A → R →+* ℂ) (hj : ∀ a, (j a).comp cs = algebraMap _ _)
    (hl : ∀ a, ∃ f : R →+* OBar p, IsLocalHom f ∧ j a = (oToC p).comp f) :
    ∃ w : I → Sheet m t.IX R,
      (∀ b c, (d b).get (w c) = if b = c then 1 else 0) ∧
      ∀ a, SheetBasis d (changeBy (j a) ∘ w) (clean E ρ s (t.map (j a))) := by
  choose y _ hy hc using fun c =>
    lift E ht hρ h (residue R) rfl residue_surjective j hj (hv.mem c)
  let M := Matrix.of (fun b c => (d b).get (y c))
  have Mr : (residue R).mapMatrix M = 1 := by
    ext b c
    change residue R ((d b).get (y c)) = _
    rw [← Coord.get_map,hy,hv.get,Matrix.one_apply]
  have hu : IsUnit M.det := by
    rw [← isUnit_map_iff (residue R)]
    rw [RingHom.map_det,Mr,Matrix.det_one]
    exact isUnit_one
  let w (c) := ∑ i, M⁻¹ i c • y i
  have hw (b c) : (d b).get (w c) = if b = c then 1 else 0 := by
    rw [← Matrix.one_apply, ← M.mul_nonsing_inv hu, Matrix.mul_apply]
    dsimp only [w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  refine ⟨w,hw,fun a => ⟨?_,?_,?_⟩⟩
  · intro c
    simp only [Function.comp_apply,w,map_sum,map_smulₛₗ]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (hc i a)
  · obtain ⟨f,_,he⟩ := hl a
    rw [he]
    exact Cuts.specialize E ht h hv.cuts f
  · intro b c
    rw [Function.comp_apply, Coord.get_map, hw, apply_ite (j a), map_one, map_zero]

theorem frame (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s)
    (j : A → R →+* ℂ) (hj : ∀ a, (j a).comp cs = algebraMap _ _)
    (hl : ∀ a, ∃ f : R →+* OBar p, IsLocalHom f ∧ j a = (oToC p).comp f) :
    ∃ d : Fin (Module.finrank (ResidueField R) (modBand ρ s m i cs t hk)) → Coord m t.IX,
    ∃ w, ∀ a, SheetBasis d (changeBy (j a) ∘ w) (clean E ρ s (t.map (j a))) := by
  have : Module.Finite (ResidueField R) (modBand ρ s m i cs t hk) := band_finite
  obtain ⟨d,v,hv⟩ := exists_sheetBasis (modBand ρ s m i cs t hk)
  obtain ⟨w,-,hw⟩ := frame_with E ht hρ h hv j hj hl
  exact ⟨d,w,hw⟩

variable [EichlerInjection]

abbrev modBandBar (ρ : Res p) (s : Signs) (m i)
    (t : Test (OBar p) GLAd) (hk : t.H ≤ K) :=
  modBand ρ s m i (algebraMap _ _) t hk

variable {t u : Test (OBar p) GLAd}

theorem mass_eq {hk : t.H ≤ K}
    (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s) :
    2 * ∑ᶠ f, mass ρ (signedMult p (t.map (oToC p)) s) m i f =
    Module.finrank (kBar p) (modBandBar ρ s m i t hk) := by
  obtain ⟨e⟩ := EichlerInjection.exists_map p m i
  obtain ⟨d,w,hw⟩ := frame e (cs := algebraMap _ _) (hk := hk) ht hρ h
    (fun _ : Unit => oToC p) (fun _ => rfl)
    (fun _ => ⟨RingHom.id _,inferInstance,rfl⟩)
  rw [← clean_finrank e,Module.finrank_eq_card_basis (hw ()).basis,Fintype.card_fin]

theorem counts (ht : Signed p t s) (hu : Signed p u s)
    (hρ : ρ.Good) (h : Tuned ρ s)
    (he : t.map (residue _) = u.map (residue _)) :
    Paired ρ (signedMult p (t.map (oToC p)) s) (signedMult p (u.map (oToC p)) s) := by
  refine ⟨fun _ _ => signed_finite, fun _ _ => signed_finite, fun m i => ?_⟩
  apply mul_left_cancel₀ (show (2 : ℕ) ≠ 0 by decide)
  rw [mass_eq (hk := Signed_le ht) ht hρ h, mul_left_comm,
    mass_eq (hk := Signed_le hu) hu hρ h]
  unfold modBandBar modBand
  rw [band_finrank (CharP.cast_eq_zero (kBar p) p) (ht.map _)]
  let rank (t : Test (kBar p) GLAd) (hk : t.H ≤ K) :=
    Module.finrank (kBar p) (band ρ s 0 0 ((residue _).comp (algebraMap _ (OBar p))) t hk)
  have : ∀ {t u}, t = u → ∀ hk hu, rank t hk = rank u hu := by rintro t u rfl; intros; rfl
  exact congrArg ((m+1) * ·) (this he (Signed_le (ht.map _)) (Signed_le (hu.map _)))

end OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse
