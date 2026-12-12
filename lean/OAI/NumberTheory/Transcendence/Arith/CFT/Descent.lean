module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Twisting
import OAI.NumberTheory.Transcendence.Arith.CFT.CharPowers

/-!
# Descent to obtain global matching

Let `ψ` be trivial on norms for the field cut by `χ`. Over any base change
where `χ` admits a match (in particular when `χ` becomes cyclotomic),
`ψ` matches a power of `χ`. We unify the exponent across base changes
using auxiliary twists, then descend matching on Frobenius values
using other auxiliary twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Place Local

variable {K L M : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField M]
  {χ : GalChar K} {ψ : Hecke K}

lemma FrobMatch.pow {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    (h : FrobMatch χ ψ ι) (k : ℕ) : FrobMatch (χ ^ k) (ψ ^ k) ι := by
  intro g hg x hx; simp [h g hg x hx]

namespace Descent

def Over (χ : GalChar K) (ψ : Hecke K) (k : ℕ) (h : K ≤ L) : Prop :=
  Match (χ.baseChange h ^ k) (ψ.baseChange (inc h))

lemma Over.mono {k : ℕ} {h : K ≤ L} (ho : Over χ ψ k h) (h' : L ≤ M) :
    Over χ ψ k (h.trans h') := by
  unfold Over at *
  have hs := ho.baseChange h'
  rw [← Hecke.baseChange_comp] at hs
  convert! hs using 1
  apply Char.ext
  intro g
  simp only [GalChar.baseChange_apply, Char.pow_apply]
  rfl

def All (χ : GalChar K) (ψ : Hecke K) (k : ℕ) : Prop :=
  ∀ {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L),
    (∃ η, Match (χ.baseChange h) η) → Over χ ψ k h

section
variable [Counts]

lemma exists_over (ha : ψ ∈ ann χ) (h : K ≤ L) (hm : ∃ η, Match (χ.baseChange h) η) :
    ∃ k, Over χ ψ k h := by
  obtain ⟨η,he⟩ := hm
  exact exists_match_pow (ann_baseChange ha h) he

lemma Over.consistent {k m : ℕ} {h : K ≤ L} {h' : K ≤ M}
    (ho : Over χ ψ k h) (ho' : Over χ ψ m h')
    (g : GK K) (hl : g ∈ GKrel K L) (hm : g ∈ GKrel K M) :
    χ g ^ k = χ g ^ m := by
  have hg : g ∈ GKrel K (L ⊔ M) := by rw [GKrel_sup]; exact ⟨hl,hm⟩
  have he := Match.eq_left (ho.mono (le_sup_left (b := M))) (ho'.mono le_sup_right) Counts.lo
  have he' := DFunLike.congr_fun he ⟨g,hg⟩
  rw [Char.pow_apply,Char.pow_apply] at he'
  exact he'

variable [CycloAux]

lemma exists_all (ha : ψ ∈ ann χ) : ∃ k, All χ ψ k := by
  obtain ⟨L,hNL,hL,hmatch,hfresh⟩ := fresh χ K
  obtain ⟨k,hk⟩ := exists_over ha hL hmatch
  refine ⟨k, fun {M} _ hM hm => ?_⟩
  obtain ⟨m,hm⟩ := exists_over ha hM hm
  obtain ⟨N,hNN,hN,hmatch',hfresh'⟩ := fresh χ (L ⊔ M)
  simp_rw [GKrel_sup] at hfresh'
  obtain ⟨n,hn⟩ := exists_over ha hN hmatch'
  have he (g : GK K) : χ g ^ k = χ g ^ n := by
    obtain ⟨δ,_,hL,hδ⟩ := hfresh g
    obtain ⟨δ',h,hN,hδ'⟩ := hfresh' (g * δ)
    rw [← hδ, ← hδ']
    exact hk.consistent hn _ (mul_mem hL h.1) hN
  unfold Over at hm ⊢
  convert hm using 1
  apply Char.ext
  intro s
  let g := Subgroup.inclusion (GK_antitone hM) s
  have hg : g ∈ GKrel K M := s.prop
  obtain ⟨δ,h,hN,hδ⟩ := hfresh' g
  rw [Char.pow_apply,Char.pow_apply]
  change χ g ^ k = χ g ^ m
  rw [he,← hδ]
  exact hn.consistent hm _ hN (mul_mem hg h.2)

end

lemma all_one (h : Match χ ψ) : All χ ψ 1 := by
  intro L _ hL _
  simpa [Over] using h.baseChange hL

namespace All

variable [CycloAux] {k : ℕ} (h : All χ ψ k) {m p : ℕ} [NeZero m] [Fact p.Prime]
include h

lemma frob_test (φ : (ZMod m)ˣ →* qbar) (hm : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
    FrobMatch (χ.baseChange (le_test χ φ) ^ k) (ψ.baseChange (inc (le_test χ φ))) ι := by
  obtain ⟨η,he,hf,_⟩ := exists_cycChar (test χ φ) φ
  have ho := h (le_test χ φ) (match_test χ φ)
  unfold Over at ho
  rw [base_test] at ho ⊢
  rw [ho.eq_right (he.pow k)]
  exact (hf _ hm _).pow _

lemma exists_uniformizer {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧
      (χ ^ k) g = ψ.component (fin (finPlace K ι)) x := by
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hg' := (mem_test χ φ g).mpr hφ
  let s : GK (test χ φ) := ⟨_,hg'⟩
  have hs : IsGeoFrobK (test χ φ) ι s⁻¹ :=
    hg.baseChange (le_test χ φ) (inv_mem hg')
  have he := h.frob_test φ hm ι s hs _ (finPlace _ ι).ord_uniformizer
  rw [Char.pow_apply, GalChar.baseChange_apply,
    Hecke.component_baseChange ψ (inc_over (le_test χ φ) ι)] at he
  rw [Char.pow_apply]
  refine ⟨_,?_,he⟩
  rw [FinPlace.ord_normMap, relF_of_frob (le_test χ φ) hg hg']
  simp

lemma matched : Match (χ ^ k) ψ := by
  filter_upwards [eventually_finPlace.mp ψ.eventually_unramified] with p hp ι g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he, (hp ι).component_eq x, (hp ι).component_eq y, hx, hy]

end All

variable [Counts] [CycloAux]

lemma matches_power (ha : ψ ∈ ann χ) : ∃ k : ℕ, Match (χ ^ k) ψ :=
  (exists_all ha).imp fun _ h => h.matched

lemma exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ := by
  have hm (ψ : ann χ) : ∃ ρ : χ.powers, Match ρ.val ψ.val := by
    obtain ⟨k,hk⟩ := matches_power ψ.prop
    exact ⟨⟨_, Char.mem_powers.mpr (χ.ker_le_pow _)⟩,hk⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext ((hf a).eq_right (he.symm ▸ hf b))
  have := finite_ann χ
  have hs : Function.Surjective f := by
    refine (Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp ?_).some).mp hi
    rw [ann_card, Nat.card_eq_finsetCard, Char.card_powers]
  obtain ⟨ψ,hψ⟩ := hs ⟨χ, Char.mem_powers.mpr le_rfl⟩
  have := hf ψ
  rw [hψ] at this
  exact ⟨_,this⟩

end Descent

open Descent

lemma WeakExistence.assemblyStep [Counts] [CycloAux] : WeakExistence := by
  intro K _ χ ψ h
  obtain ⟨_,he⟩ := matches_power (χ := χ) (mem_ann.mpr ((ψ.baseChange_eq_one _).mpr h))
  exact ⟨_,he⟩

lemma Match.exists_uniformizer [CycloAux] (h : Match χ ψ)
    {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧ χ g = ψ.component (fin (finPlace K ι)) x := by
  simpa only [pow_one] using All.exists_uniformizer (all_one h) hg

end OAI.NumberTheory.Transcendence.Arith.CFT
