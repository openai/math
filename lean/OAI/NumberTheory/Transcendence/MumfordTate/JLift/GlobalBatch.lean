module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalPrime
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LocalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GenerationSpec

import OAI.NumberTheory.Transcendence.Arith.Local.Frob

/-!
# Simultaneous lifting with local properties and generation

Paper 1 §J-lift (globalization). Key step. At large primes:
labelled local lifts prescribe inertia, also away from p
using unipotent lifting. Central lifting then gives global lifts.
After one finite extension also deal with the rest of the primes.

This part is conditional on "prepared" data from geometry,
and the local, generation and central-lifting theorems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global

open J Groups Arith.Local Matrix Filter Topology

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}
variable {p : Nat.Primes}

open Deep Arith

variable {K L : IntermediateField ℚ ℂ}

abbrev FieldId := {K : IntermediateField ℚ ℂ // NumberField K}

def extensions : Filter (IntermediateField ℚ ℂ) :=
  Filter.map (fun K : FieldId => K.val) atTop

instance : extensions.NeBot := by
  have : IsDirectedOrder FieldId := by
    use fun K L => ?_
    have := K.prop
    have := L.prop
    exact ⟨⟨K.val ⊔ L.val, inferInstance⟩, Subtype.coe_le_coe.mp le_sup_left, Subtype.coe_le_coe.mp le_sup_right⟩
  have : Nonempty FieldId := ⟨⟨⊥,inferInstance⟩⟩
  unfold extensions
  infer_instance

lemma eventually_numberField : ∀ᶠ (L : IntermediateField ℚ ℂ) in extensions, NumberField L :=
  eventually_map.mpr (Eventually.of_forall fun L : FieldId => L.prop)

lemma eventually_ge (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ L in extensions, K ≤ L :=
  eventually_map.mpr (eventually_ge_atTop (⟨K,inferInstance⟩ : FieldId))

lemma atAll_restrict {B : Subalgebra ℚ_[p] (BD p)} {r : GK K →* GL n ℚ_[p]}
    (a : AtAll G B r) (h : K ≤ L) : AtAll G B (restrict r h) := by
  intro ι m _ _ f
  obtain ⟨X,j,k⟩ := a ι m f
  exact ⟨X,j,fun g => k ⟨g,localGal_antitone _ h g.prop⟩⟩

lemma atAll_st {r : GK K →* GL n ℚ_[p]} (a : AtAll G (BC p) r) : AtAll G (BS p) r := by
  intro ι m _ _ f
  obtain ⟨X,⟨j₁,j₂⟩,k⟩ := a ι m f
  have le : BC p ≤ BS p := le_sup_left
  exact ⟨X,⟨fun i j => le (j₁ i j),fun i j => le (j₂ i j)⟩,k⟩

lemma unram_cofinite (L : IntermediateField ℚ ℂ) [NumberField L] :
    ∀ᶠ (p : Nat.Primes) in cofinite, UnramField L p := eventually_inertia_le L

lemma globalInertia_base (h : K ≤ L) (un : UnramField L p) :
    (globalInertia L p).map (Subgroup.inclusion (GK_antitone h)) = globalInertia K p := by
  rw [globalInertia,Subgroup.map_iSup]
  refine iSup_congr fun ι => le_antisymm ?_ ?_
  · rintro _ ⟨σ,hσ,rfl⟩
    exact hσ
  · intro σ hσ
    obtain ⟨x,hx,e⟩ := hσ
    exact ⟨resK L ι ⟨x,un ι hx⟩, ⟨x,hx,rfl⟩,Subtype.ext e⟩

lemma generatedAt_base {ρ : GK K →* GL n ZHat} (h : K ≤ L) (un : UnramField L p)
    (g : GeneratedAt c ρ p) : GeneratedAt c (restrict ρ h) p := by
  rw [GeneratedAt,inertiaImage,←globalInertia_base h un,Subgroup.map_map] at g
  exact g

def Full (G : Model n) (r : GK K →* GL n ℤ_[p]) : Prop :=
  closure (SetLike.coe ((globalInertia K p).map r)) = G.pts ℤ_[p]

lemma full_restrict {r : GK K →* GL n ℤ_[p]} (h : K ≤ L) (un : UnramField L p)
    (full : Full G r) : Full G (restrict r h) := by
  rw [Full,←globalInertia_base h un,Subgroup.map_map] at full
  exact full

/-! ## Hypotheses -/

structure Prepared [NumberField K] (c : Cover G) (μ : Cochar n qbar)
    (μ' : Cochar (Fin c.m) qbar) (ρ : GK K →* GL n ZHat) (b : ℕ) : Prop where
  ready : CentralLift.Ready K (c.Z ℂ).ncard
  gen : Generating G μ
  maximal : c.IsMaximal μ
  lift : c.IsLift μ μ'
  good : c.Good
  mod : ∀ᶠ (p : Nat.Primes) in cofinite, c.ModGood p
  cont (p : Nat.Primes) : Continuous (localRep ρ p)
  star (p : Nat.Primes) (g) : localRep ρ p g ∈ c.star ℤ_[p]
  unram (p : Nat.Primes) : Unram (rat (localRep ρ p)) b
  away (p : Nat.Primes) : Away (rat (localRep ρ p))
  per (L : IntermediateField ℚ ℂ) [NumberField L] (e : K ≤ L) :
    LocalGood c μ' (restrict ρ e)
  generated : ∀ᶠ (p : Nat.Primes) in cofinite, GeneratedAt c ρ p
  rb : ∀ᶠ (p : Nat.Primes) in cofinite, RB G ρ p 2

/-! ## Desired simultaneous lifts -/

abbrev Batch (K : IntermediateField ℚ ℂ) (n : Type) [DecidableEq n] [Fintype n] :=
  (p : Nat.Primes) → GK K →* GL n ℤ_[p]

structure Fine (c : Cover G) (ρ : GK K →* GL n ZHat) (b : ℕ)
    (r : GK K →* GL (Fin c.m) ℤ_[p]) : Prop extends IntLift c (localRep ρ p) r where
  st : AtAll (p := p) c.H (BS p) (rat r)
  away : Away (rat r)
  unram : Unram (rat r) b

structure FineBatch (c : Cover G) (ρ : GK K →* GL n ZHat) (b : ℕ)
    (r : Batch K (Fin c.m)) : Prop where
  fine (p : Nat.Primes) : Fine c ρ b (r p)
  crys : ∀ᶠ (p : Nat.Primes) in cofinite, AtAll (p := p) c.H (BC p) (rat (r p))
  full : ∀ᶠ (p : Nat.Primes) in cofinite, Full c.H (r p)

variable {ρ : GK K →* GL n ZHat} {b : ℕ}

lemma Fine.base {r : GK K →* GL (Fin c.m) ℤ_[p]} (h : Fine c ρ b r)
    (e : K ≤ L) : Fine c (restrict ρ e) b (restrict r e) :=
  ⟨h.toIntLift.base e,atAll_restrict h.st e,away_restrict h.away e,unram_restrict h.unram e⟩

lemma FineBatch.base [NumberField L] {r : Batch K (Fin c.m)} (h : FineBatch c ρ b r)
    (e : K ≤ L) : FineBatch c (restrict ρ e) b (fun p => restrict (r p) e) where
  fine p := (h.fine p).base e
  crys := h.crys.mono fun _ hp => atAll_restrict hp e
  full := ((unram_cofinite L).and h.full).mono fun _ hp => full_restrict e hp.1 hp.2

namespace Prepared

variable {μ : Cochar n qbar} {μ' : Cochar (Fin c.m) qbar}
variable [StructureTheory] [NumberField K] (h : Prepared c μ μ' ρ b)
include h

lemma every (p : Nat.Primes) :
    ∀ᶠ L in extensions, ∀ e : K ≤ L, ∃ r : GK L →* GL (Fin c.m) ℤ_[p],
      Fine c (restrict ρ e) b r := by
  obtain ⟨M,hM,f,r,lift,away⟩ := small_prime h.good (h.cont p) (h.star p) (h.away p)
  have g := lift.globalLift h.good
  have unram : Unram (rat r) b := lift_unram h.good (unram_restrict (h.unram p) f) g away
  obtain ⟨N,hN,t,st⟩ := (h.per M f).potential p _ g
  filter_upwards [eventually_ge N] with L le e
  exact ⟨_,lift.base (t.trans le),atAll_restrict st le,
    away_restrict away (t.trans le),unram_restrict unram (t.trans le)⟩

variable [GenerationLift] [CentralLift.Theory]

lemma all_large :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (e : K ≤ L),
      ∀ᶠ (p : Nat.Primes) in cofinite, ∃ r : GK L →* GL (Fin c.m) ℤ_[p],
        Fine c (restrict ρ e) b r ∧ AtAll (p := p) c.H (BC p) (rat r) ∧ Full c.H r := by
  obtain ⟨L,hL,e,w⟩ :=
    CentralLift.Theory.exists_works K _ h.good.iso.order_pos h.ready
  have loc : LocalGood c μ' ρ := h.per K le_rfl
  obtain ⟨N,loc⟩ := loc.large
  obtain ⟨M,gen⟩ := GenerationLift.generation h.gen h.maximal h.lift N
  refine ⟨L,hL,e,?_⟩
  filter_upwards [h.mod, unram_cofinite K, unram_cofinite L, h.generated, h.rb, loc M, gen]
    with p hg uk ul generated rb loc gen
  obtain ⟨s,cs,spec⟩ := loc (fun g => star_rat h.good (h.star p g))
  have cont := (openEmbedding_rationalize p).continuous.comp (h.cont p)
  obtain ⟨r,gr,matchr,away⟩ :=
    glue_prime e w hg ul cont (fun g => ⟨_,h.star p g,rfl⟩) (h.away p) (h.unram p) cs
  obtain ⟨r,lift,rfl⟩ := integralize (φ := localRep ρ p) hg gr
  obtain ⟨cr,label⟩ := spec _ gr matchr
  have full := gen ρ r generated rb lift.mem uk label
  refine ⟨_,⟨lift.base e,atAll_restrict (atAll_st cr) e,away,?_⟩,
    atAll_restrict cr e,full_restrict e ul full⟩
  exact lift_unram h.good (unram_restrict (h.unram p) e) ((lift.base e).globalLift h.good) away

lemma all :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (e : K ≤ L),
      ∃ r, FineBatch c (restrict ρ e) b r := by
  obtain ⟨M,hM,f,t⟩ := h.all_large
  obtain ⟨s,hs,ht⟩ := t.exists_mem
  have small := (show sᶜ.Finite from hs).eventually_all.mpr (fun p _ => h.every p)
  obtain ⟨L,hL,e,sm⟩ :=
    (eventually_numberField.and ((eventually_ge M).and small)).exists
  have each (p : Nat.Primes) : ∃ r : GK L →* GL (Fin c.m) ℤ_[p],
      Fine c (restrict ρ (f.trans e)) b r ∧
      (p ∈ s → AtAll (p := p) c.H (BC p) (rat r) ∧ (UnramField L p → Full c.H r)) := by
    by_cases hp : p ∈ s
    · obtain ⟨r,fine,cr,full⟩ := ht p hp
      exact ⟨_,fine.base e,fun _ => ⟨atAll_restrict cr e,fun un => full_restrict e un full⟩⟩
    · obtain ⟨r,fine⟩ := sm p hp (f.trans e)
      exact ⟨_,fine,fun h => (hp h).elim⟩
  choose r fine cf using each
  refine ⟨L,hL,f.trans e,r,fine,?_,?_⟩
  · filter_upwards [hs] with p hp using (cf p hp).1
  · filter_upwards [hs, unram_cofinite L] with p hp un using (cf p hp).2 un

end Prepared
end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global
