module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Art
public import OAI.NumberTheory.Transcendence.Arith.CFT.Link
import OAI.NumberTheory.Transcendence.Arith.CFT.LocalLink
import OAI.NumberTheory.Transcendence.Arith.CFT.Globalize
import OAI.NumberTheory.Transcendence.Arith.CFT.Compactness
import OAI.NumberTheory.Transcendence.Arith.CFT.CompactRange
import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-! # Global to local reciprocity over ℚₚ

In a local completion of degree one, the link on inertia or Frobenius
lifts is explicit: the local cyclotomic character determines the unit
part. This gives the compatibility `IsArt.link` over ℚ; by globalization
(extending any finite quotient of local Galois, allowing the number field
to vary), it also proves that cyclotomic and unramified characters capture
all abelian extensions of ℚₚ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity
open Arith Arith.Local Arith.CFT

variable {q : Nat.Primes}

section AnyField
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K] (v : PPlace K p)

def pushQp : ℚ_[p]ˣ →* v.place.Completionˣ :=
  Units.map (algebraMap ℚ_[p] _).toMonoidHom

lemma val_pushQp (x) : (pushQp v x).val = algebraMap ℚ_[p] _ x.val := rfl

lemma continuous_pushQp : Continuous (pushQp v) :=
  Units.continuous_map (continuous_algebraMap ..)

lemma norm_pushQp (x) : ‖(pushQp v x).val‖ = ‖x.val‖ := norm_algebraMap' ..

lemma pushQp_surjective (hd : v.val.deg = 1) : Function.Surjective (pushQp v) := by
  intro y
  obtain ⟨x, hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (v.finrank.trans hd)).surjective y.val
  refine ⟨Units.mk0 x ?_, Units.ext hx⟩
  intro h
  exact y.ne_zero (by rw [← hx, h, map_zero])

lemma fieldNorm_pushQp (x) :
    Algebra.norm ℚ_[p] (pushQp v x).val = x.val ^ v.val.deg := by
  rw [val_pushQp, Algebra.norm_algebraMap, v.finrank]

end AnyField

variable [Reciprocity]

lemma IsArt.link_of_split
    {K : IntermediateField ℚ ℂ} [NumberField K] (ι : qbar →+* Qpbar q)
    (hK : localGal K ι = ⊤)
    (g : localGal K ι) {x} (ha : IsArt q x g) :
    Link (resK K ι g) (Idele.single _ (pushQp (pPlace K ι) x)) := by
  have hd : (finPlace K ι).deg = 1 := by
    rw [← finrank_localField, ← index_localGal, hK, Subgroup.index_top]
  have hq : (finPlace K ι).asIdeal.absNorm = q.val := by
    rw [FinPlace.absNorm_eq, (mul_eq_one.mp hd).2, pow_one, resPrime_finPlace]
  obtain ⟨f₀, hf, hi⟩ := ha.1
  let f : localGal K ι := ⟨f₀, by rw [hK]; trivial⟩
  let i := (f ^ x.val.valuation)⁻¹ * g
  have hi' : (i : GQp q) ∈ inertia q := by
    change (f₀ ^ x.val.valuation)⁻¹ * (g : GQp q) ∈ inertia q
    rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv,
      (mul_inv_mem_inertia_iff ..).mp hi, inv_mul_cancel]
  obtain ⟨y, hy, h⟩ := exists_link_degree ι f i (by rw [resCard_eq_absNorm, hq]; exact hf)
    hi' x.val.valuation
  rw [show f ^ x.val.valuation * i = g from mul_inv_cancel_left ..] at h
  obtain ⟨z, rfl⟩ := pushQp_surjective (pPlace K ι) hd y
  have hn := h.norm_eq ι g
  rw [fieldNorm_pushQp, show (pPlace K ι).val.deg = 1 from hd, pow_one, hy, hq,
    eq_div_iff z.ne_zero, ← ha.2] at hn
  have hne : ((cyc q g).val : ℚ_[q]) ≠ 0 := fun h0 => (cyc q g).ne_zero (Subtype.ext h0)
  rwa [← show z = x from Units.ext (mul_left_cancel₀ hne hn)]

local notation "B" => (⊥ : IntermediateField ℚ ℂ)

lemma IsArt.link {x g} (ha : IsArt q x g) (v : PPlace B q) :
    Link (K := B) ⟨loc q g, by rw [GK_bot]; trivial⟩
      (Idele.single _ (pushQp v x)) := by
  rw [Subsingleton.elim v (pPlace B (embed q))]
  exact ha.link_of_split _ (localGal_bot _) ⟨g, by rw [localGal_bot]; trivial⟩

theorem LocalKW.assemblyStep : LocalKW where
  kw q g hi hc := by
    have ha : IsArt q 1 g := (isArt_iff_pair _ _).mpr
      ⟨by simpa using (show residueAction q g = 1 from
         (ker_residueAction q).ge hi), by simp [hc]⟩
    apply mem_of_mod_abelian isClosed_closure (Subgroup.le_topologicalClosure _)
    intro A _ _ _ _ χ hχ _
    let H : Subgroup (GQp q) := ⊤
    obtain ⟨K, hK, e, F, hF⟩ := globalize (embed q) (H := H) isOpen_univ
      (χ.comp H.subtype) (show IsOpen ((χ ∘ H.subtype) ⁻¹' {1}) from
        (isOpen_discrete _).preimage (hχ.comp continuous_subtype_val))
    let h : H := ⟨g, trivial⟩
    have hl := ha.link_of_split (embed q) e.symm (Subgroup.inclusion e.le h)
    rw [map_one, map_one] at hl
    exact (hF h).symm.trans (hl.eval_one F)

end OAI.NumberTheory.Transcendence.Modularity
