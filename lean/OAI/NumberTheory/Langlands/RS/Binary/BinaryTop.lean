module

public import OAI.NumberTheory.Langlands.RS.CuspGenericity.CuspGenericAPI
public import OAI.NumberTheory.Langlands.RS.Binary.BinaryLocal
public import OAI.NumberTheory.Langlands.RS.Binary.Seed
public import OAI.NumberTheory.Langlands.RS.Balance
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-! Padding via Eisenstein series, from local binary packets and seeds. -/

public section

namespace OAI.NumberTheory.Langlands.RS.Binary

open Langlands

open Filter Langlands.MGL _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

variable (F) in
@[expose]
def SeedTheory : Prop :=
  ∀ {a b} [NeZero a] [NeZero b] (τ : UCusp F a) (σ : UCusp F b)
    {z} {A : Family (a+b) F},
    (∀ v, Evaluates (τ.loc.toFamily v) (σ.loc.toFamily v)
      (standardTargets τ.loc σ.loc v) z (A v)) →
    ∀ {ψ : AddCharacter (Adele F)}, ψ.IsGlobal → HasSeed a b ψ z A

variable (F) in
structure LocalPackets : Prop where
  arch (v : InfinitePlace F) : ArchPacket v.toPlace.Comp
  nonarch (v : FinPlace F) : NonarchPacket v.toPlace.Comp

private theorem ready [HaveEisenstein F]
    (a b : ℕ) [NeZero a] [NeZero b]
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal) :
    ∀ᶠ z in atTop, ∀ {A : Family (a+b) F},
      HasSeed a b ψ z A → ∃ (r : Automorphic A) (c : ℂ),
        c.re = -z * (a / (a+b : ℝ)) ∧ r.Ready ψ c := by
  filter_upwards [HaveEisenstein.exists_eisenstein (F := F) rfl
    (NeZero.pos a) (NeZero.pos b)] with z hz A h
  obtain ⟨φ,hgood,hcut,⟨c,hc,he⟩,x,hx,hres,hne⟩ := h
  obtain ⟨e,heis⟩ := hz hgood
  obtain ⟨y,hy⟩ := heis.generic hψ hcut ⟨x,hne⟩
  exact ⟨⟨e, fun x => (heis.moderate x).rat⟩, c, hc, heis.moderate,
    fun x => heis.eigen (he x), ⟨x,hx,heis.restricted hres⟩,
    y, fun h => hy (congrFun h 1)⟩

private lemma cocountable_forall {ι : Type} [Countable ι] {P : ℝ → ι → Prop}
    (h : ∀ i, ∀ᶠ z in cocountable, P z i) :
    ∀ᶠ z in cocountable, ∀ i, P z i := by
  apply mem_cocountable.mpr
  refine (Set.countable_iUnion (fun i => mem_cocountable.mp (h i))).mono ?_
  intro z hz
  obtain ⟨i,hi⟩ := not_forall.mp hz
  exact Set.mem_iUnion.mpr ⟨i,hi⟩

private lemma assemble (h : LocalPackets F)
    (d : Balanced) {a b} [NeZero a] [NeZero b]
    (π : AutoFamily F (d.rank (a+b))) (τ : AutoFamily F a) (σ : AutoFamily F b)
    (ht : τ.SphericalAE) (hs : σ.SphericalAE)
    (gπ : π.Generic) (gτ : τ.Generic) (gσ : σ.Generic) :
    ∀ᶠ z in cocountable, ∃ A : Family (a+b) F,
      (∀ v, Partner (A v) z (τ.toFamily v) (σ.toFamily v) (standardTargets τ σ v)
        d (π.toFamily v)
        (((π.pair τ).translate (left b z) * (π.pair σ).translate (right a)).unarch v)
        (binaryGamma (π v) (τ v) (σ v) z)) ∧
      A.HasEigen (shifted (satakeSeq τ) (left b z) + shifted (satakeSeq σ) (right a)) := by
  have hn := cocountable_forall fun v =>
    h.nonarch v d _ _ (π v.toPlace) (τ _) (σ _) (gπ _) (gτ _) (gσ _)
  filter_upwards [hn] with z hz
  choose X hX he using hz
  choose Y hY using fun v => h.arch v d _ _ (π v.toPlace) (τ _) (σ _) z
  let A : Family (a+b) F
    | .finite v => X v
    | .infinite v => Y v
  refine ⟨A, ?_, ?_⟩
  · rintro (v|v)
    · rw [EulerData.unarch, EulerData.localFinite_mul, EulerData.localFinite_translate,
        EulerData.localFinite_translate, EulerData.localFinite, EulerData.localFinite,
        ← v.resCard_comp]
      exact hX _
    · exact hY _
  · filter_upwards [ht,hs] with v hv hw
    rw [Pi.add_apply, shifted, shifted, ← v.resCard_comp]
    exact he v hv hw

private lemma choose_aux {P Q : ℝ → Prop} (h : ∀ᶠ z in cocountable, P z)
    (h' : ∀ᶠ z in atTop, Q z) : ∃ z, P z ∧ Q z := by
  obtain ⟨c,hc⟩ := eventually_atTop.1 h'
  by_contra! hn
  have hcnt : (Set.Ioi c).Countable := (mem_cocountable.mp h).mono
    (fun z hz hp => hn z hp (hc z (le_of_lt hz)))
  have hz := hcnt.measure_zero MeasureTheory.volume
  simp at hz

-- With z sufficiently large, the first constituent can be tested at s while
-- staying away from both possible pole locations for the padded product,
-- and testing the second constituent in a right half-plane.
private lemma far (a b : ℕ) [NeZero b] (s : ℂ) (r : ℝ) :
    ∀ᶠ z : ℝ in atTop, 1 < (s-left b z).re + -z * (a / (a+b : ℝ)) ∧
      r < (s-left b z + right a).re := by
  have h : (a:ℝ) / (a+b : ℝ) < 1 := by
    have := NeZero.pos b
    rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_right _ (by positivity)
  have he := (tendsto_id.atTop_mul_const (sub_pos.mpr h)).eventually
    (eventually_gt_atTop (1-s.re+b/2))
  filter_upwards [he, eventually_gt_atTop (r-s.re+b/2+a/2)] with z he hz
  simp [left,right]
  simp only [id_eq] at he
  constructor <;> linarith

theorem padding [CuspGenericity F]
    [IntegralFactorization F] [HaveGlobalFE F] [HaveEisenstein F]
    [HaveMirabolic F] [Satake.Unramified] [Satake.Law]
    (hf : FactorRules F) (h : CuspPackets F) {ψ : AddCharacter (Adele F)} (hψ : Standard ψ)
    (hg : SeedTheory F) (hl : LocalPackets F) : Padding F := by
  intro d a b _ _ π τ σ s r
  have ht := NeZero.pos a
  have hs := NeZero.pos b
  have := d.neZero_rank (a+b)
  have hn := NeZero.pos (d.rank (a+b))
  obtain ⟨z,⟨A,hA,he⟩,hz,hfar⟩ := choose_aux
    (assemble hl d π.loc τ.loc σ.loc (h.spherical τ) (h.spherical σ)
      (CuspGenericity.generic hn π) (CuspGenericity.generic ht τ)
      (CuspGenericity.generic hs σ))
    ((ready a b hψ.isGlobal.inv).and (far a b s r))
  obtain ⟨p,c,hp,-⟩ := h.packet π hψ.isGlobal
  obtain ⟨q,e,he',hq⟩ := hz (hg τ σ (fun v => (hA v).eval) hψ.isGlobal.inv)
  obtain ⟨hw,ho⟩ := h.balance hψ π hp hq (fun v => (hA v).unique) he
    (((cuspDatum_withRoots hf (h.spherical π) (h.spherical τ)).translate _).mul
      ((cuspDatum_withRoots hf (h.spherical π) (h.spherical σ)).translate _))
    (fun v => (hA v).test)
  refine ⟨_, _, hw, fun hd => ⟨?_, hfar.2⟩⟩
  have hh : 1 < (s-left b z).re + (c+e).re := by
    rw [Complex.add_re, hp.re, zero_add, he']
    exact hfar.1
  by_contra! hn
  rcases ((ho hd _).2 hn).1 with h₀|h₁
  · rw [h₀, Complex.neg_re, neg_add_cancel] at hh; exact not_lt_of_ge zero_le_one hh
  · rwa [h₁, Complex.sub_re, Complex.one_re, sub_add_cancel, lt_self_iff_false] at hh

end OAI.NumberTheory.Langlands.RS.Binary
