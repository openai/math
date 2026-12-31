module

public import OAI.NumberTheory.Langlands.GrunwaldAPI
import OAI.NumberTheory.Langlands.Grunwald.Kummer
import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.GroupTheory.Langlands.TopTransfer
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Transfer in Grunwald's theorem

For prime exponent r we can transfer down from fields containing μ_r:
adjoining those roots costs degree strictly less than r. This reduces
the problem to Kummer theory and weak approximation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Grunwald

open GroupTheory.Langlands Langlands RepresentationTheory.Langlands
open Topology

variable {G H B : Type} [Group G] [Group H] [Group B]
variable {k : Type} [Field k]

/-- Norming characters through an index less than r. -/
lemma transfer (f : H →* G) [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [IsTopologicalGroup H]
    (hf : IsOpenEmbedding f) [f.range.FiniteIndex]
    (r : Nat.Primes) (hd : f.range.index < r.val)
    (χ : H →* k) (ho : IsOpen (χ.ker : Set H)) (hp : χ ^ r.val = 1) :
    ∃ ξ : G →* k, IsOpen (ξ.ker : Set G) ∧ ξ ^ r.val = 1 ∧
      ∀ {B : Type} [Group B] (u : B →* G) (ψ : B →* k),
        ψ ^ r.val = 1 →
        (∀ (t : B) h z, u t * z = z * f h → χ h = ψ t) →
        ∀ t, ξ (u t) = ψ t := by
  classical
  let d := f.range.index
  have hd' : (d * d.factorial).Coprime r.val := by
    apply Nat.Coprime.mul_left
    · exact (r.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (show 0 < Nat.card (G ⧸ f.range) from Nat.card_pos) hd)).symm
    · exact (r.prop.coprime_iff_not_dvd.mpr (mt r.prop.dvd_factorial.mp hd.not_ge)).symm
  obtain ⟨m,-,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hd' r.prop.one_lt
  let n := d.factorial * m
  rw [mul_assoc, mul_comm d] at hm
  change n*d % _ = _ at hm
  let I := G ⧸ f.range
  let : Fintype I := Fintype.ofFinite _
  have hi : Fintype.card I = d := (Nat.card_eq_fintype_card ..).symm
  let c : CosetSection f := default
  let ξ := (Units.coeHom k).comp (ver f χ.toHomUnits ^ n)
  have hξ (g : G) : ξ g = ∏ i : I, χ (c.cocycle (g ^ n) i) := by
    rw [show ξ g = Units.coeHom k (ver f χ.toHomUnits g ^ n) from rfl,
      ← map_pow, ver_eq_prod f _ hf.injective c, map_prod]
    rfl
  refine ⟨ξ, ?_, ?_, ?_⟩
  · let : TopologicalSpace k := ⊥
    have : DiscreteTopology k := ⟨rfl⟩
    have hc : Continuous χ.toHomUnits := by
      apply continuous_of_continuousAt_one
      apply continuousAt_const (y := (1:kˣ)) |>.congr
      filter_upwards [ho.mem_nhds χ.ker.one_mem] with g hg
      exact Units.ext hg.symm
    have : Continuous ξ := (continuous_of_discreteTopology (f := Units.coeHom k)).comp
      ((continuous_ver f χ.toHomUnits hf hc).pow n)
    exact (isOpen_discrete {1}).preimage this
  · ext g
    rw [MonoidHom.pow_apply,hξ, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun _ _ => DFunLike.congr_fun hp _
  · intro B _ u ψ hψ huv t
    have hperm : (MulAction.toPermHom G I) ((u t)^n) = 1 := by
      rw [map_pow]
      dsimp only [n]
      rw [pow_mul, show d.factorial = Nat.card (Equiv.Perm I) by
            rw [Nat.card_eq_fintype_card,Fintype.card_perm,hi],
          pow_card_eq_one', one_pow]
    have hx (i : I) : χ (c.cocycle ((u t)^n) i) = ψ (t^n) := by
      have hfix : (u t)^n • i = i := DFunLike.congr_fun hperm i
      apply huv _ _ (c i)
      rw [map_pow]
      exact (by simpa only [hfix] using (c.mul_cocycle ((u t)^n) i).symm)
    rw [hξ]
    simp_rw [hx, Finset.prod_const, Finset.card_univ, hi, map_pow, ← pow_mul]
    have hpt : ψ t ^ r.val = 1 := DFunLike.congr_fun hψ t
    rw [← Nat.mod_add_div (n*d) r.val, hm, pow_add, pow_mul, hpt, one_pow, mul_one,pow_one]

lemma saturate {J : Type} {A : J → Type} [∀ j, Group (A j)]
    {f : H →* G} {u : B →* G} {a : ∀ j, A j →* H} {b : ∀ j, A j →* B} {r}
    (h : MackeyCondition f u a b r) {χ : H →* k} {ψ : B →* k}
    (hχ : ∀ j x, χ (a j x) = ψ (b j x))
    (t : B) (w : H) (z : G) (he : u t * z = z * f w) :
    χ w = ψ t := by
  obtain ⟨j,s,v,hz⟩ := h.surj z
  have hr : u (s⁻¹*t*s) * r j = r j * f (v⁻¹*w*v) := by
    rw [map_mul,map_mul,map_mul,map_mul,map_inv,map_inv,
      mul_assoc,hz, show r j = _ from eq_inv_mul_of_mul_eq hz]
    rw [mul_assoc, ← mul_assoc (u t), he]
    group
  obtain ⟨x,hx,hy⟩ := h.stabilizer hr
  specialize hχ j x
  rw [hx,hy] at hχ
  rw [map_mul,map_mul,mul_comm _ (χ w),mul_assoc, ← map_mul (x := v⁻¹),inv_mul_cancel,
      map_one,mul_one] at hχ
  rw [hχ,map_mul,map_mul,mul_comm _ (ψ t),mul_assoc, ← map_mul (x := s⁻¹),inv_mul_cancel,
      map_one,mul_one]

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable [CharZero k] [IsAlgClosed k]
variable (r : Nat.Primes)
    (S : Set (Place F)) (hS : S.Finite)
    (ψ : (v : Place F) → AbsGal v.Comp →* k)
    (hopen : ∀ v ∈ S, IsOpen ((ψ v).ker : Set (AbsGal v.Comp)))
    (hpow : ∀ v ∈ S, (ψ v)^r.val = 1)

include hS hopen hpow in
lemma descend (f : ClosureHom F E) (hd : f.base.degree < r.val)
    {ζ : E} (hζ : IsPrimitiveRoot ζ r.val) :
    ∃ χ : AbsGal F →* k, IsOpen (χ.ker : Set (AbsGal F)) ∧ χ ^ r.val = 1 ∧
      ∀ v ∈ S, ∀ g, χ (v.loc.galMap g) = ψ v g := by
  have : NeZero r.val := ⟨r.prop.ne_zero⟩
  let J (v : Place F) := {w : Place E // w.restrict f.base = v}
  let b (v : Place F) (w : J v) := ClosureHom.of (Place.map f.base w.property)
  have : Finite S := hS
  have : ∀ v, Finite (J v) := fun v => Place.finite_fiber ..
  let L := Σ v : S, J v.val
  have hi : Function.Injective (fun x : L => x.2.val) := by
    rintro ⟨v,w⟩ ⟨u,w'⟩ h
    change w.val = w'.val at h
    have h' : v = u := Subtype.ext (by rw [← w.property,h,w'.property])
    subst u
    rw [Subtype.ext h]
  obtain ⟨χ,hχ,hp,hg⟩ := easy hζ _ hi
    (fun x => (ψ x.1.val).comp (b _ x.2).galMap.toMonoidHom)
    (fun x => (hopen _ x.1.property).preimage (b _ x.2).galMap.continuous)
    (fun x => MonoidHom.ext fun g => DFunLike.congr_fun (hpow _ x.1.property) ((b _ x.2).galMap g))
  have hd' : f.range.index < r.val := by rwa [f.index_range f.finite]
  obtain ⟨ξ,hξ,hq,H⟩ := transfer f.galMap.toMonoidHom (f.isOpenEmbedding_galMap f.finite)
    r hd' χ hχ hp
  refine ⟨ξ,hξ,hq,fun v hv => H v.loc.galMap.toMonoidHom _ (hpow v hv) ?_⟩
  choose z hz using fun w : J v =>
    Place.exists_isLocRep f v _ w.property (b v w) rfl
  exact saturate
    (Place.mackey f v _ Subtype.val_injective (fun u h => ⟨⟨_,h⟩,rfl⟩)
      (b v) (fun w => Place.continuous_map ..) z hz)
    (fun w => hg ⟨⟨v,hv⟩,w⟩)

open Polynomial IntermediateField

include hS hopen hpow in
public theorem exists_char :
    ∃ χ : AbsGal F →* k, IsOpen (χ.ker : Set (AbsGal F)) ∧ χ ^ r.val = 1 ∧
      ∀ v ∈ S, ∀ g, χ (v.loc.galMap g) = ψ v g := by
  have : NeZero r.val := ⟨r.prop.ne_zero⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgClosure F) (cyclotomic r.val F)
    (degree_cyclotomic_pos _ _ r.prop.pos).ne'
  let L := F⟮z⟯
  have hi : IsIntegral F z := ⟨_,cyclotomic.monic ..,hz⟩
  have : FiniteDimensional F L := adjoin.finiteDimensional hi
  have := NumberField.of_module_finite F L
  refine descend r S hS ψ hopen hpow (.of (algebraMap F L)) ?_
    (ζ := ⟨z,mem_adjoin_simple_self F z⟩) ?_
  · rw [ClosureHom.of_base,RingHom.degree_algebraMap]
    have h := natDegree_le_of_dvd (minpoly.dvd F z hz) (cyclotomic_ne_zero _ _)
    rw [natDegree_cyclotomic, ← adjoin.finrank hi] at h
    exact h.trans_lt (Nat.totient_lt _ r.prop.one_lt)
  · refine IsPrimitiveRoot.of_map_of_injective ?_ L.val.injective
    rwa [← eval_map_algebraMap,map_cyclotomic, ← IsRoot.def,isRoot_cyclotomic_iff] at hz

end OAI.NumberTheory.Langlands.Grunwald
