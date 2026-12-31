module

public import OAI.NumberTheory.Langlands.GrunwaldAPI
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.Grunwald.Existence
import OAI.NumberTheory.Langlands.Grunwald.Kummer
import OAI.NumberTheory.Langlands.ClosureHom.Factor
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.LocalFieldFinite
import OAI.NumberTheory.Langlands.DegreeMap
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Galois.Infinite

/-!
# A marking character

Pick a rational place so split its entire local absolute Galois group
maps into a prescribed normal open. Use uniformizer Kummer theory there,
then our approximation theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Grunwald

section Kummer

open Polynomial IntermediateField

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {r : Nat.Primes}

lemma ordInt_nat_pow (x : K) (n : ℕ) : ordInt (x^n) = n * ordInt x := by
  simpa using ordInt_zpow x (n:ℤ)

/-- Inertia moves a prime root of a uniformizer. The simple
extension is totally ramified, so stabilizer surjects in degree. -/
lemma inertia_moves {β : AlgClosure K}
    (hβ : β ^ r.val = algebraMap K _ (uniformizer K)) :
    ∃ g ∈ AbsGal.inertia K, g β ≠ β := by
  obtain ⟨s,hs⟩ : ∃ s : AbsGal K, s β ≠ β := by
    by_contra! hs
    obtain ⟨x,rfl⟩ : β ∈ Set.range (algebraMap K _) :=
      by rwa [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    rw [← map_pow] at hβ
    have h := congrArg ordInt ((algebraMap K _).injective hβ)
    rw [ordInt_nat_pow,ordInt_uniformizer] at h
    have hd : (r.val:ℤ) ∣ 1 := ⟨_,h.symm⟩
    exact r.prop.not_dvd_one (by exact_mod_cast hd)
  let L := K⟮β⟯
  have hi : IsIntegral K β := Algebra.IsIntegral.isIntegral β
  have : FiniteDimensional K L := adjoin.finiteDimensional hi
  let y : L := ⟨β,mem_adjoin_simple_self _ _⟩
  have hd : r.val ≤ ramIndex K L := by
    have hp : y ^ r.val = algebraMap K L (uniformizer K) := Subtype.ext hβ
    have h := ord_algebraMap_uniformizer K L
    rw [← coe_ordInt ((_root_.map_ne_zero (algebraMap K L)).mpr (uniformizer K).ne_zero), ← hp,
      ordInt_nat_pow, ← WithTop.coe_natCast, WithTop.coe_eq_coe] at h
    have hm : (r.val:ℤ) ∣ ramIndex K L := ⟨_,h.symm⟩
    exact Nat.le_of_dvd (ramIndex_pos K L) (by exact_mod_cast hm)
  have hd' : Module.finrank K L ≤ r.val := by
    rw [adjoin.finrank hi, ← show (X ^ r.val - C (uniformizer K:K)).natDegree = r.val from natDegree_X_pow_sub_C]
    exact natDegree_le_of_dvd
      (minpoly.dvd K β (by simpa [sub_eq_zero] using hβ))
      ((monic_X_pow_sub_C _ r.prop.ne_zero).ne_zero)
  have hr : resDegree K L = 1 := by
    rw [← ramIndex_mul_resDegree] at hd'
    exact le_antisymm ((Nat.mul_le_mul_left_iff (ramIndex_pos K L)).mp
      (by simpa using hd'.trans hd)) (resDegree_pos K L)
  let f := ClosureHom.ofEmb (algebraMap K L) L.val.toRingHom (fun _ => rfl)
  obtain ⟨x,hx⟩ := AbsGal.degree_surjective L (AbsGal.degree K s)⁻¹
  have hb : f.bar β = algebraMap L _ y := ClosureHom.ofEmb_bar _ _ _ y
  have hfix : f.galMap x β = β := f.bar.injective
    (by rw [f.bar_galMap,hb,x.commutes])
  refine ⟨s*f.galMap x, ?_, by rwa [AlgEquiv.mul_apply,hfix]⟩
  rw [AbsGal.mem_inertia,map_mul,AbsGal.degree_galMap f (continuous_algebraMap ..),
    hx,hr,pow_one,mul_inv_cancel]

lemma inertia_char (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (i : AlgClosure ℚ →+* AlgClosure K)
    {ζ : AlgClosure ℚ} (hζ : IsPrimitiveRoot ζ r.val)
    (hz : i ζ ∈ Set.range (algebraMap K (AlgClosure K))) :
    ∃ χ : AbsGal K →* k, IsOpen (χ.ker : Set (AbsGal K)) ∧ χ ^ r.val = 1 ∧
      ∃ g ∈ AbsGal.inertia K, IsPrimitiveRoot (χ g) r.val := by
  have : NeZero r.val := ⟨r.prop.ne_zero⟩
  let b := algebraMap K (AlgClosure K)
  obtain ⟨z,hz⟩ := hz
  have hz' : IsPrimitiveRoot z r.val := IsPrimitiveRoot.of_map_of_injective
    (by rw [show b z = _ from hz]; exact hζ.map_of_injective i.injective) b.injective
  obtain ⟨β,hβ⟩ := IsAlgClosed.exists_pow_nat_eq (b (uniformizer K)) r.prop.pos
  have hne : β ≠ 0 := fun hh =>
    ((_root_.map_ne_zero b).mpr (uniformizer K).ne_zero)
      (hβ.symm.trans (by rw [hh,zero_pow r.prop.ne_zero]))
  obtain ⟨χ,hχ,hp,hg⟩ := kummer hz' β hne _ hβ
  have hp' := (pow_post b χ _).mpr hp
  obtain ⟨ψ,hψ⟩ := descendHom i (b.toMonoidHom.comp χ)
    (fun g => descendRoot hζ i _ (DFunLike.congr_fun hp' g))
  obtain ⟨g,gin,gm⟩ := inertia_moves hβ
  let e := (IsAlgClosed.lift : AlgClosure ℚ →ₐ[ℚ] k).toRingHom
  refine ⟨e.toMonoidHom.comp ψ, by rwa [ker_post, ← ker_post i, hψ,ker_post],
    by rwa [pow_post, ← pow_post i,hψ], g,gin, ?_⟩
  have hne : χ g ≠ 1 := fun he => gm (by rw [hg,he,map_one,one_mul])
  have hpr : IsPrimitiveRoot (χ g) r.val := by
    have : Fact r.val.Prime := ⟨r.prop⟩
    exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (DFunLike.congr_fun hp g) hne)
  have heq : i (ψ g) = b (χ g) := DFunLike.congr_fun hψ g
  exact (IsPrimitiveRoot.of_map_of_injective
    (by rw [heq]; exact hpr.map_of_injective b.injective)
    i.injective).map_of_injective e.injective

end Kummer

open _root_.Filter Topology PNT Multiplicative

lemma local_all {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (H : Subgroup (AbsGal K)) (hc : IsClosed (H : Set (AbsGal K)))
    (hf : ∀ g, AbsGal.degree K g = ofAdd 1 → g ∈ H) (g : AbsGal K) : g ∈ H := by
  let d := AbsGal.degree K
  let f := AbsGal.aFrob K
  have hd : d f = ofAdd 1 := AbsGal.degree_aFrob _
  have hm : d g ∈ d '' H := by
    have : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
    apply (hc.isCompact.image d.continuous).isClosed.closure_subset
    have hz : DenseRange (fun n : ℕ => ofAdd (n : ZHat)) := ZHat.denseRange_natCast
    refine closure_mono ?_ (hz (d g))
    rintro _ ⟨n,rfl⟩
    exact ⟨f^n, H.pow_mem (hf f hd) n, by
      change d (f^n) = _
      rw [map_pow,hd]
      change n • (1 : ZHat) = _
      exact nsmul_one _⟩
  obtain ⟨x,hx,he⟩ := hm
  have h : g * (x⁻¹ * f) ∈ H :=
    hf _ (show d _ = _ by rw [map_mul,map_mul,map_inv,he, mul_inv_cancel_left,hd])
  exact (H.mul_mem_cancel_right (H.mul_mem (H.inv_mem hx) (hf _ hd))).mp h

variable {F : Type} [Field F] [NumberField F]

lemma split_frequently [FrobeniusDensity]
    {S : Set (AbsGal F)} (hS : S ∈ 𝓝 1) :
    ∃ᶠ v : FinPlace F in cofinite, ∀ x g, g⁻¹ * v.loc.galMap x * g ∈ S := by
  obtain ⟨L,_,_,hl⟩ := (krullTopology_mem_nhds_one_iff_of_normal ..).mp hS
  let N := L.fixingSubgroup
  have hn : N.Normal := (InfiniteGalois.normal_iff_isGalois _).mpr ⟨⟩
  have ho : IsOpen (N : Set (AbsGal F)) := L.fixingSubgroup_isOpen
  refine ((FrobeniusDensity.frequently ho ⟨1,N.one_mem⟩).filter_mono degreeOne_le_cofinite).mono ?_
  rintro v ⟨t,ht⟩ x g
  apply hl
  apply hn.conj_mem'
  change x ∈ N.comap v.loc.galMap.toMonoidHom
  exact local_all _
    (show IsClosed (v.loc.galMap ⁻¹' N) from (N.isClosed_of_isOpen ho).preimage v.loc.galMap.continuous)
    (fun a ha => show _ ∈ N from
      by simpa [mul_assoc] using hn.conj_mem' _ (ht a ha) t) x

lemma patch {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (r : Nat.Primes) (a : Place F) (φ : AbsGal a.Comp →* k)
    (ho : IsOpen (φ.ker : Set (AbsGal a.Comp))) (hp : φ ^ r.val = 1)
    (S : Set (Place F)) (hS : S.Finite) :
    ∃ χ : AbsGal F →* k, IsOpen (χ.ker : Set (AbsGal F)) ∧ χ ^ r.val = 1 ∧
      (∀ v ∈ S, v ≠ a → ∀ g, χ (v.loc.galMap g) = 1) ∧
      ∀ g, χ (a.loc.galMap g) = φ g := by
  classical
  let ψ := Function.update (fun v : Place F => (1 : AbsGal v.Comp →* k)) a φ
  have ho' (v) : IsOpen ((ψ v).ker : Set (AbsGal v.Comp)) := by
    by_cases h : v = a
    · subst v; simpa [ψ]
    · simp [ψ,h]
  have hp' (v) : (ψ v)^r.val = 1 := by
    by_cases h : v = a
    · subst v; simpa [ψ]
    · simp [ψ,h]
  obtain ⟨χ,H,P,E⟩ := exists_char r _ (hS.insert a) ψ (fun v _ => ho' v) (fun v _ => hp' v)
  exact ⟨χ,H,P,fun v hv hn g => by rw [E v (Or.inr hv)]; simp [ψ,hn],
    fun g => by rw [E a (Or.inl rfl)]; simp [ψ]⟩

/-- Conjugating a local inertia element moves it onto another local branch. -/
lemma shift (e : ClosureHom ℚ F) (q : FinPlace ℚ)
    (hspl : ∀ x g, g⁻¹ * q.loc.galMap x * g ∈ e.range)
    (w : FinPlace F) (hw : w.restrict e.base = q)
    (x) (hx : x ∈ AbsGal.inertia w.Comp) (g) (hg : g ∉ e.range) :
    ∃ m', e.galMap m' = g⁻¹ * e.galMap (w.loc.galMap x) * g ∧
      ∃ v : FinPlace F, v.restrict e.base = q ∧ v ≠ w ∧
        ∃ n ∈ AbsGal.inertia v.Comp, IsConj (v.loc.galMap n) m' := by
  let J := {v : FinPlace F // v.restrict e.base = q}
  let i : J := ⟨w, hw⟩
  let b (j : J) := ClosureHom.of
    (Place.map (w := j.val.toPlace) (v := q.toPlace) e.base (congrArg _ j.property))
  have hb j : Continuous (b j).base := Place.continuous_map ..
  choose r hr using fun j : J => Place.exists_isLocRep e q.toPlace
    j.val.toPlace (congrArg Place.finite j.property) (b j) rfl
  have M := FinPlace.mackey e q _ Subtype.val_injective
    (fun v h => ⟨⟨v,h⟩,rfl⟩) b hb r hr
  obtain ⟨j,t,u,he⟩ := M.surj (r i * g)
  change q.loc.galMap t * r j = r i * g * e.galMap u at he
  have hn : j.val ≠ w := by
    intro h
    rw [show j = i from Subtype.ext h] at he
    apply hg
    have hs := hspl t (r i)
    rw [mul_assoc,he,mul_assoc,inv_mul_cancel_left] at hs
    exact (e.range.mul_mem_cancel_right (show e.galMap u ∈ e.range from ⟨_,rfl⟩)).mp hs
  let y := (b i).galMap x
  have hy : q.loc.galMap y * r i = r i * e.galMap (w.loc.galMap x) := M.comm i x
  let s := t⁻¹ * y * t
  have hs : s ∈ AbsGal.inertia q.Comp :=
    Subgroup.Normal.conj_mem' inferInstance _
      (((b i).galMap_mem_inertia (hb i) x).mpr hx) _
  obtain ⟨z,hz⟩ := hspl s (r j)
  change e.galMap _ = _ at hz
  obtain ⟨n,hn',hnz⟩ := M.stabilizer (i := j)
    (show q.loc.galMap s * r j = r j * e.galMap z by rw [hz]; group)
  refine ⟨u * z * u⁻¹, ?_, j.val, j.property, hn, n, ?_, ?_⟩
  · rw [map_mul,map_mul,hz,map_inv,show r j = _ from (eq_inv_mul_iff_mul_eq.mpr he)]
    dsimp only [s]
    rw [map_mul,map_mul,map_inv, show q.loc.galMap y = _ from eq_mul_inv_iff_mul_eq.mpr hy]
    group
  · exact ((b j).galMap_mem_inertia (hb j) _).mp (hn'.symm ▸ hs)
  · rw [show j.val.loc.galMap n = _ from hnz]
    exact isConj_iff.mpr ⟨u,rfl⟩

open Polynomial

public theorem assembled [FrobeniusDensity] : GrunwaldAPI where
  exists_char := exists_char
  exists_marker e k _ _ _ r S hS := by
    have : NeZero r.val := ⟨r.prop.ne_zero⟩
    obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgClosure ℚ) (cyclotomic r.val ℚ)
      (degree_cyclotomic_pos _ _ r.prop.pos).ne'
    rw [← eval_map_algebraMap,map_cyclotomic, ← IsRoot.def,isRoot_cyclotomic_iff] at hζ
    have hstab := stabilizer_isOpen_of_isIntegral (K := ℚ) ζ
    obtain ⟨q,hq,hfresh⟩ := ((split_frequently (inter_mem
      ((e.isOpen_range e.finite).mem_nhds e.range.one_mem)
      (hstab.mem_nhds (MulAction.stabilizer (AbsGal ℚ) ζ).one_mem))).and_eventually
        (hS.image (fun v => v.restrict e.base)).compl_mem_cofinite).exists
    obtain ⟨w,hw⟩ := FinPlace.restrict_surjective e.base q
    let b := (ClosureHom.of
      (Place.map (w := w.toPlace) (v := q.toPlace) e.base (congrArg _ hw)))
    let f := b.comp q.loc
    have hm : f.bar ζ ∈ Set.range (algebraMap w.Comp _) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro g
      rw [← f.bar_galMap]
      congr 1
      rw [show f.galMap g = _ from b.comp_galMap_apply q.loc g]
      simpa using (show _ = ζ from (hq (b.galMap g) 1).2)
    obtain ⟨φ,ho,hp,x,hx,hpr⟩ := inertia_char k f.bar hζ hm
    obtain ⟨χ,hχ,hχp,htr,hφ⟩ := patch r w.toPlace φ ho hp _
      ((hS.union (FinPlace.finite_fiber e.base q)).image Place.finite)
    have hwS : w ∉ S := fun h => hfresh ⟨w,h,hw⟩
    refine ⟨χ,hχ,hχp,
      fun v hv => htr v.toPlace ⟨v, Or.inl hv,rfl⟩ (by
        rintro h; exact hwS (Place.finite.inj h ▸ hv)),
      w.loc.galMap x, (hφ x).symm ▸ hpr, ⟨w,hwS,x,hx,rfl⟩, fun g hg => ?_⟩
    obtain ⟨m,hm,v,hv,hn,n,hi,hc⟩ :=
      shift e q (fun x g => (hq x g).1) w hw x hx g hg
    refine ⟨m,hm,?_,v,(fun h => hfresh ⟨v,h,hv⟩),n,hi,hc⟩
    obtain ⟨y,rfl⟩ := isConj_iff.mp hc
    have he : χ (v.loc.galMap n) = 1 := htr v.toPlace ⟨v,Or.inr hv,rfl⟩ (fun h => hn (Place.finite.inj h)) n
    rw [map_mul,map_mul,he,mul_one, ← map_mul,mul_inv_cancel,map_one]

end OAI.NumberTheory.Langlands.Grunwald
