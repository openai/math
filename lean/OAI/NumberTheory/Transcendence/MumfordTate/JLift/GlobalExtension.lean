module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalProduct
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Potential
import OAI.NumberTheory.Transcendence.Arith.Local.Place
import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageDepth

/-!
# Preparing the field and obtaining the adelic lift

Paper 1 §J-lift. In addition to the local theorem use the following
data, over F (the component field):
* exact downstairs description;
* uniform unipotence, unramifiedness and good periods for X;
* adapted cocharacter setup, with maximal cover;
* qualitative RB over each fixed extension.

We can prepare the representation as required in Batch by extending F,
then apply the simultaneous lifting and full product results.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global

open J Groups Arith.Local Matrix Filter Topology

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}
variable {K : IntermediateField ℚ ℂ} [NumberField K] {X : Sys K n}
variable {ρ : GK K →* GL n ZHat}

variable (realizes : ∀ p g, X.rhoAdic p g = rat (localRep ρ p) g)

include realizes in
lemma away_at (u : UniformUnipotent X) (ℓ : Nat.Primes) :
    ∀ᶠ L in extensions, ∀ (e : K ≤ L) (p : Nat.Primes), p ≠ ℓ →
      ∀ (ι : qbar →+* Qpbar ℓ), ∀ g ∈ J.inertiaAt L ι,
        IsUnip (rat (localRep (restrict ρ e) p) g) := by
  choose H ho un using u ℓ
  obtain ⟨M,hM,-,cut⟩ := finite_control K (fun ι => SetLike.coe (H ι))
    (fun ι => (ho ι).mem_nhds (H ι).one_mem)
  filter_upwards [eventually_ge M] with L le e p ne ι g hg
  obtain ⟨j,σ,rfl,cut⟩ := cut ι
  obtain ⟨x,rfl⟩ := (inertiaAt_iff _ _).mp hg
  have hx : x.val ∈ localGal K j := by
    rw [← localGal_pre K j σ]
    exact localGal_antitone _ e x.prop.2
  have z := un j p ne ⟨_,hx⟩ (cut (localGal_antitone _ le x.prop.2)) x.prop.1
  rw [realizes] at z
  change IsUnip (rat (localRep ρ p)
      (Subgroup.inclusion (GK_antitone e) (resI L _ x)))
  have m : Subgroup.inclusion (GK_antitone e) (resI L _ x) = σ⁻¹ * resK K j ⟨_,hx⟩ * (σ⁻¹)⁻¹ := by
    rw [inv_inv]
    exact Subtype.ext (resQ_pre ..)
  rw [m,map_mul,map_mul,map_inv _ σ⁻¹]
  exact conj_unip _ z

include realizes in
lemma away_all (u : UniformUnipotent X) {b} (un : ∀ p, Unram (rat (localRep ρ p)) b) :
    ∀ᶠ L in extensions, ∀ (e : K ≤ L) p, Away (rat (localRep (restrict ρ e) p)) := by
  have cof : ∀ᶠ p : Nat.Primes in cofinite, b < p.val := FineBatch.threshold.mpr ⟨b,fun _ => id⟩
  have fin : Set.Finite {p : Nat.Primes | ¬ b < p.val} := cof
  filter_upwards [fin.eventually_all.mpr (fun ℓ _ => away_at realizes u ℓ)]
    with L h e p ℓ ne ι g hg
  by_cases hp : b < ℓ.val
  · exact (unram_restrict (un p) e ne hp ι g hg).symm ▸ isUnip_one
  · exact h ℓ hp e p ne ι g hg

open Arith

variable {b a : ℕ} {l : List (Row c)}

lemma eventually_star (d : ImageDescription ρ c b a l) :
    ∀ᶠ L in extensions, ∀ (e : K ≤ L) (p : Nat.Primes) g, localRep (restrict ρ e) p g ∈ c.star ℤ_[p] := by
  have near := (d.rep.continuous_joint.tendsto 1).eventually
    (by rw [map_one]; exact d.germ)
  obtain ⟨M,hM,-,em,s⟩ := exists_galois_GK_subset' K near
  filter_upwards [eventually_ge M] with L le e p g
  exact (s (Subgroup.inclusion (GK_antitone le) g)).mp ⟨_,rfl⟩ p

omit [NumberField K] in
open NumberField InfinitePlace in
lemma ti (h : Complex.I ∈ K) : IsTotallyComplex K := by
  refine ⟨fun _ => not_isReal_iff_isComplex.mp (fun hr => ?_)⟩
  have e : (⟨Complex.I,h⟩ : K)^2 = -1 := Subtype.ext Complex.I_sq
  have := congrArg (embedding_of_isReal hr) e
  rw [map_pow,map_neg,map_one] at this
  exact (neg_neg_of_pos zero_lt_one).not_ge (this ▸ sq_nonneg _)

include realizes in
lemma lift [StructureTheory] [GenerationLift] [CentralLift.Theory]
    (loc : LocalTheorem)
    {μ z} {μ' : Cochar (Fin c.m) qbar}
    (setup : TameSetup X ρ G μ z) (ac : ACGood X) (u : UniformUnipotent X)
    (d : ImageDescription ρ c b a l)
    (reduced : G.Reduced ∧ c.H.Reduced) (gen : Generating G μ)
    (maximal : c.IsMaximal μ) (lift : c.IsLift μ μ')
    {B : ℕ} (unram : ∀ p : Nat.Primes, B < p.val → UnramifiedAt ρ p)
    (rb : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (e : K ≤ L),
      ∀ᶠ p in cofinite, RB G (restrict ρ e) p 2) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (e : K ≤ L),
      NumberField.IsTotallyComplex L ∧
      HasLift c (fun p => rat (localRep (restrict ρ e) p)) := by
  have un (p) : Unram (rat (localRep ρ p)) B := by
    intro ℓ ne gt ι g hg
    have v : localRep ρ p g = 1 := unram ℓ gt p ne (inertiaAt_le _ _ hg)
    exact (congrArg (rationalize p) v).trans (map_one _)
  obtain ⟨K₀,h₀,e₀,per⟩ := loc setup ac d.good reduced.1 reduced.2 lift
  obtain ⟨K₁,h₁,e₁,ready⟩ := CentralLift.Theory.exists_ready K₀ _ d.good.iso.order_pos
  obtain ⟨N,hN,eN,away,star⟩ := (eventually_numberField.and
    ((eventually_ge K₁).and ((away_all realizes u un).and (eventually_star d)))).exists

  have e := (e₀.trans e₁).trans eN
  have large : ∀ᶠ p : Nat.Primes in cofinite, b < p.val :=
    FineBatch.threshold.mpr ⟨b,fun _ => id⟩
  have prepared : Prepared c μ μ' (restrict ρ e) B :=
    { ready := ready.mono eN
      gen := gen
      maximal := maximal
      lift := lift
      good := d.good
      mod := large.mono d.mod_good
      cont p := (d.rep.continuous_localRep p).comp (continuous_subtype_val.subtype_mk _)
      star := star e
      unram p := unram_restrict (un p) e
      away := away e
      per L _ le := per L ((e₁.trans eN).trans le)
      generated := (large.and (unram_cofinite N)).mono fun p hp =>
        generatedAt_base e hp.2 (d.inertia p hp.1)
      rb := rb N e }

  obtain ⟨M,hM,t,r,batch⟩ := prepared.all
  obtain ⟨L,hL,t',ans⟩ := batch.exists_lift d.good (rich_of_report d (e.trans t))
  exact ⟨L,hL,e.trans (t.trans t'),ti (t' (t (eN ready.1))),ans⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global
