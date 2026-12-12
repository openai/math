module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerAd
import OAI.NumberTheory.Transcendence.Arith.Adele.Global
import OAI.NumberTheory.Transcendence.Arith.Place.BaseField
import OAI.NumberTheory.Transcendence.Arith.CFT.LocalLink
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-!
# Detecting λ in F(ad)

When p=2 we need λ(=obs) nonzero on F(ad). Consider the regular
coefficient case and field E fixed by the projective kernel.
Cocycles can be pushed out to F(ad) so tracing means augmentation.
Thus for an input in G_E, trace becomes a sum of character values
on conjugates; if the input is Artin at an auxiliary prime on a local
unit, this evaluates the idèle character on that ℚ-base idèle mapped up to E.
We only need these inputs (all in G_E by unramifiedness).

Thus to produce in F(ad) nonzero total trace evaluated at √2, lift a
character of E nonzero on the corresponding idèle; this was detected by
the optimal window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

open Arith Local Function
open Representation hiding Equiv
open Module (finrank)

variable {p : Nat.Primes} {G : Type} [Group G]

open CFT

variable {S Q : Finset Nat.Primes} {E : IntermediateField ℚ ℂ}

namespace Atlas

variable {a : GQ →* G} (A : Atlas a E (1 : G))
include A

lemma ker_eq : a.ker = GK E := Subgroup.ext fun g => by
  rw [← A.stabilizer, smul_eq_mul, mul_one]
  rfl

lemma surjective : Surjective a := fun g => by
  simpa [smul_eq_mul] using A.reach g

variable [NumberField E]

lemma galois : IsGalois ℚ E := by
  rw [← normal_GK_iff, ← A.ker_eq]
  infer_instance

open Idele

lemma augmentation [Fintype G]
    (z : F S Q a (perm (ZMod p) G G))
    {f} (h : Compatible (chHom (A.evaluation p S Q z)) f)
    {g : GK E} {x} (hx : Link g x) :
    ∑ i : G, z.val.1 g i =
      (f (map (algebraMap ℚ E) (normMap (algebraMap ℚ E) x))).toAdd := by
  have := A.galois
  choose s hs using fun t : Gal(E/ℚ) => restrictK_surjective E t⁻¹
  have eq (t) (σ) : a (s t) = a σ ↔ t⁻¹ = restrictK E σ := by
    rw [← hs, a.eq_iff, (restrictK E).eq_iff, A.ker_eq, ker_restrictK]
  symm
  rw [map_normMap, map_prod, toAdd_prod]
  refine Fintype.sum_bijective (fun t => a (s t)) ⟨?_, ?_⟩ _ _ ?_
  · intro t t' he
    exact inv_injective (((eq ..).mp he).trans (hs t'))
  · intro i
    obtain ⟨σ,rfl⟩ := A.surjective i
    exact ⟨(restrictK E σ)⁻¹, (eq ..).mpr (inv_inv _)⟩
  · intro t
    have hl : GalLift (s t) t.toRingEquiv.symm.toRingHom := by
      change GalLift _ (↑(t⁻¹) : E →+* E)
      rw [← hs]
      exact inclQbar_restrictK E (s t)
    have hg : a g = 1 := A.ker_eq.ge g.prop
    change (f (map t.toRingEquiv.toRingHom x)).toAdd = _
    rw [map_equiv, ← h (hx.pull hl)]
    change z.val.1 ((s t)⁻¹ * g.val * s t) 1 = _
    rw [(mem_F.mp z.prop).toCoc.shift 1 (s t) _ (by rw [hg, one_smul]), smul_eq_mul, mul_one]

end Atlas

open Idele

section
variable [NumberField E] {q : Nat.Primes}

def transfer (x : Idele E) : Idele E :=
  map (algebraMap ℚ E) (normMap (algebraMap ℚ E) x)

structure Thread (q : Nat.Primes) (x : Idele E) : Prop where
  clean : x ∈ level ∅
  square (w : PPlace E q) : (x w.place).val ^ 2 = 2
  away (r : Nat.Primes) : r ≠ q → ∀ w : PPlace E r, x w.place = 1

lemma thread_single (v : PPlace E q) (y : v.place.Completionˣ)
    (hy : y ∈ v.place.subgroup) (hs : (Algebra.norm ℚ_[q] y.val) ^ 2 = 2) :
    Thread q (transfer (single _ y)) := by
  constructor
  · exact (map_mem_level _ ∅ _).mpr (normMap_mem_level _ ((single_mem_level _).mpr fun _ => hy))
  · intro w
    let b : PPlace ℚ q := Classical.arbitrary _
    rw [transfer, normMap_single (b.rat_comap v), map_apply_of (b.rat_comap w), single_same]
    change (Place.map _ (b.rat_comap w) _) ^ 2 = _
    rw [PPlace.map_rat, b.ratEquiv_normMap, ← map_pow, hs, map_ofNat]
  · intro r h w
    let b : PPlace ℚ q := Classical.arbitrary _
    let c : PPlace ℚ r := Classical.arbitrary _
    have ne : c.place ≠ b.place := fun e =>
      h (Subtype.ext (by rw [← c.prop, ← b.prop, Place.fin.inj e]))
    rw [transfer, normMap_single (b.rat_comap v), map_apply_of (c.rat_comap w), single_ne ne, map_one]

lemma thread_prod (x : Q → Idele E) (hx : ∀ q, Thread q.val (x q)) :
    (∏ q, x q) ∈ level ∅ ∧ rootTuple Q (∏ q, x q) := by
  refine ⟨prod_mem (fun q _ => (hx q).clean), fun q hq v => ?_⟩
  rw [Idele.prod_apply, Finset.prod_eq_single_of_mem (⟨q,hq⟩ : Q) (Finset.mem_univ _)]
  · exact (hx ⟨q,hq⟩).square v
  · exact fun q' _ ne => (hx q').away _ (fun e => ne (Subtype.ext e.symm)) _

lemma thread_art [Reciprocity] (hq : q.val ≠ 2)
    (hu : ∀ g ∈ inertia q, loc q g ∈ GK E) (r : ℚ_[q]ˣ) (hr : r.val ^ 2 = 2) :
    ∃ (g : GK E) (x : Idele E), g.val = loc q (art q r) ∧ Link g x ∧ Thread q (transfer x) := by
  have hv : r.val.valuation = 0 := by
    have h := r.val.valuation_pow 2
    rw [hr, ← Nat.cast_ofNat, Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two).not.mpr hq)] at h
    omega
  have hi : art q r ∈ inertia q := by
    obtain ⟨_,_,h⟩ := (isArt_art r).1
    simpa [hv] using h
  let a : localGal E (embed q) := ⟨art q r,hu _ hi⟩
  obtain ⟨y,hy,h⟩ := exists_link_inertia _ a hi
  refine ⟨_,_,rfl,h,thread_single (pPlace E (embed q)) _ hy ?_⟩
  have h₁ := h.norm_eq _ a
  rw [mem_subgroup_ord.mpr hy, zpow_zero, one_div] at h₁
  have h₂ := (isArt_art r).2
  rw [hv, zpow_zero] at h₂
  rw [← inv_inj.mp ((inv_eq_of_mul_eq_one_left h₂).trans h₁)]
  exact hr
end

lemma exists_push (ρ : Res p) [Fintype (projG ρ)] :
    ∃ f : (perm (ZMod p) (projG ρ) (projG ρ)).IntertwiningMap (ad ρ),
      ∀ x, (f x).trace = ∑ g, x g := by
  obtain ⟨m,hm⟩ := Matrix.trace_surjective (n := Fin 2) (1 : ZMod p)
  let e := permEquiv (ZMod p) (projG ρ) (projG ρ)
  refine ⟨((ad ρ).leftRegularMapEquiv.symm m).comp e.symm.toIntertwiningMap, ?_⟩
  intro x
  obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective x
  change (((ad ρ).leftRegularMapEquiv.symm m)
    (e.toLinearEquiv.symm (e.toLinearEquiv x))).trace = _
  rw [LinearEquiv.symm_apply_apply]
  change _ = ∑ g, x.coeff g
  simp [Matrix.trace_sum, trace_ad, hm, Finsupp.sum_fintype]

lemma Ready.detection [Reciprocity] [Existence] {ρ : Res p} (R : Ready ρ S Q)
    (hp : p.val = 2) (root : ∀ q : Q, ℚ_[q.val]ˣ) (hr : ∀ q, (root q).val ^ 2 = 2) :
    ∃ z : F S Q (α ρ) (ad ρ), obs root z.val.1 ≠ 0 := by
  obtain ⟨E,hE,W,A,rfl,rfl,hW⟩ := R.regular_window
  let := Fintype.ofFinite (projG ρ)
  choose g x hg hx ht using fun q : W.Q => thread_art (E := E)
    (fun h => (W.split _ q.prop).1 (Subtype.ext (h.trans hp.symm)))
    (fun _ hi => A.ker_eq.le (R.cover.unram _ (fun h => W.notT q.prop (W.sub h)) _ hi))
    _ (hr q)
  obtain ⟨hc,hs⟩ := thread_prod _ ht
  obtain ⟨χ,f,h,hn⟩ := W.visible (hW.avoids hp _ hc hs)
  obtain ⟨z,rfl⟩ := A.evaluation_surjective R.cover χ
  obtain ⟨φ,hφ⟩ := exists_push ρ
  refine ⟨Fmap _ _ _ φ z, ?_⟩
  suffices obs root (φ ∘ z.val.1) = (f (∏ q, transfer (x q))).toAdd from
    fun he => hn (Multiplicative.toAdd.injective (this.symm.trans he))
  rw [map_prod, toAdd_prod, obs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [comp_apply, hφ, ← hg, A.augmentation z h (hx q)]
  rfl

end OAI.NumberTheory.Transcendence.Modularity.Def.Selmer
