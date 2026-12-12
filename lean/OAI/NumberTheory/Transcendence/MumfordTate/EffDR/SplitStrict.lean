module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.LogGamma
public import OAI.NumberTheory.Transcendence.Geo.Log.DivisorSpec
public import OAI.NumberTheory.Transcendence.Geo.Log.SNCDivisors

/-!
# Global sections chart with irreducible principal boundary

Strictness here needs care. It's not enough that global log functions
generate the stalks modulo units; local relations must lift. We show all
global log functions have monomial expressions up to global units.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  {P : Prelog A} {Q : Prelog B} {R : Prelog C}
  {f : A →+* B} {g : B →+* C}

lemma of_comp_generated {φ : P.Hom Q f} {ψ : Q.Hom R g}
    (k : (ψ.comp φ).IsStrict) (h : Q.IsLog)
    (gen : ∀ n, ∃ m u, n = φ.map m * h.unit u) :
    ψ.IsStrict := by
  let τ := (Q.push g).toAssoc.comp (Q.pushHom g)
  let u := k.desc (assoc_isLog _) (RingHom.id C) (τ.comp φ)
  refine criterion u ?_ ?_
  · intro n
    change (u.comp ψ).map n = τ.map n
    obtain ⟨m,v,rfl⟩ := gen n
    rw [map_mul, map_mul, map_unit _ h (assoc_isLog _), map_unit _ h (assoc_isLog _)]
    exact congrArg₂ (· * ·) (k.desc_apply _ _ _ _) rfl
  · intro a b e
    exact k.ext (assoc_isLog _) (fun _ => e _)

end OAI.NumberTheory.Transcendence.Prelog.Hom.IsStrict

namespace OAI.NumberTheory.Transcendence.LogSch

open Prelog

section

variable (L : LogSch)

lemma evGlob_regAt (a) (x) : L.X.RegAt x (fun y => L.evGlob y a) :=
  L.glob_regOn a x trivial

lemma realize_glob (s : L.X.Raw) (h : ∀ x, L.X.RegAt x s) :
    ∃ a, ∀ x, L.evGlob x a = s x :=
  ⟨Sheets.mkGlobal _ _ (Sheets.global_of_regAt (fun x => (h x).to𝒪)), fun _ => rfl⟩

lemma evGlob_eventually_associated (a b) (x)
    (h : Associated (L.evGlob x a) (L.evGlob x b)) :
    ∀ᶠ y in 𝓝 x, Associated (L.evGlob y a) (L.evGlob y b) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨s,hs,hx⟩ := L.X.exists_regAt (u : L.X.Os x)
  have h' := ((L.evGlob_regAt a x).mul hs).eventuallyEq (L.evGlob_regAt b x)
    ((congrArg (L.evGlob x a * ·) hx).trans hu)
  filter_upwards [h', hs.eventually_isUnit (hx.symm ▸ u.isUnit)] with y e i using ⟨i.unit,e⟩

lemma evGlob_associated (a b)
    (hr : ∀ x, L.evGlob x a ∈ (L.X.Os x)⁰)
    (h : ∀ x, Associated (L.evGlob x a) (L.evGlob x b)) :
    Associated a b := by
  choose u hu using h
  have r (x) : L.X.RegAt x (fun y => u y) := by
    obtain ⟨s,hs,hx⟩ := L.X.exists_regAt (u x : L.X.Os x)
    have h' := ((L.evGlob_regAt a x).mul hs).eventuallyEq (L.evGlob_regAt b x)
      ((congrArg (L.evGlob x a * ·) hx).trans (hu x))
    exact hs.congr (h'.mono fun y e =>
      (mul_cancel_left_mem_nonZeroDivisors (hr y)).mp (e.trans (hu y).symm))
  obtain ⟨v,hv⟩ := L.realize_glob _ r
  have i := (L.isUnit_glob v).mpr (fun x => by rw [hv]; exact (u x).isUnit)
  refine ⟨i.unit, L.glob_ext fun x => ?_⟩
  rw [map_mul, i.unit_spec, hv, hu]

end

private lemma overlap {X : Type} [TopologicalSpace X] {s : Set X}
    (h : IsPreirreducible s) {x y} (hx : x ∈ s) (hy : y ∈ s)
    {p q : X → Prop} (hp : ∀ᶠ z in 𝓝 x, p z) (hq : ∀ᶠ z in 𝓝 y, q z) :
    ∃ z ∈ s, p z ∧ q z := by
  obtain ⟨u,i,ou,xu⟩ := mem_nhds_iff.mp hp
  obtain ⟨v,j,ov,yv⟩ := mem_nhds_iff.mp hq
  obtain ⟨z,hz,zu,zv⟩ := h u v ou ov ⟨x,hx,xu⟩ ⟨y,hy,yv⟩
  exact ⟨z,hz,i zu,j zv⟩

section

variable (L : LogSch) {ι : Type} [Fintype ι] {S : Scheme.{0}} {f : L.X ⟶ S}
    {D : ι → L.X.IdealSheafData}
    (h : f.SNC D)
    (irr : ∀ i, IsPreirreducible ((D i).support : Set L.X))
    (z : ι → L.glob.M)
    (hz : ∀ i x, (D i).stalk x = Ideal.span {L.evGlob x (L.glob.α (z i))})
    (freeAt : ∀ x, (L.log.stalk x).IsFreeChart
      (fun i => (L.chartGlob.stalk x).map (z i)))

private abbrev powMon (n : FreeM ι) : L.glob.A :=
  L.glob.α ((freeChart z).map n)

omit [Fintype ι] in
include freeAt in
private lemma comp_strict (x : L.X) :
    ((L.chartGlob.stalk x).log.comp (freeChart z)).IsStrict := by
  apply (IsFreeChart.iff_strict _ _ _).mp (freeAt x)
  intro i
  rw [Hom.comp_map, MonoidHom.comp_apply, freeChart_gen]

omit [Fintype ι] in
include freeAt in
private lemma pow_local (n : L.glob.M) (x : L.X) :
    ∃ k, Associated (L.evGlob x (L.powMon z k)) (L.evGlob x (L.glob.α n)) := by
  obtain ⟨k,u,e⟩ := (L.comp_strict z freeAt x).surj (L.isLog x)
    ((L.chartGlob.stalk x).map n)
  refine ⟨k,u,?_⟩
  rw [L.evGlob_alpha n x, e, map_mul, IsLog.α_unit]
  rfl

private lemma pow_eval (n : FreeM ι) (x) :
    L.evGlob x (L.powMon z n) =
      ∏ i, L.evGlob x (L.glob.α (z i)) ^ n.toAdd i := by
  change L.evGlob x (L.glob.α (FreeM.lift z n)) = _
  rw [FreeM.lift_fintype, map_prod, map_prod]
  simp only [map_pow]

include h hz

private lemma pow_assoc (n m : FreeM ι) (x) :
    Associated (L.evGlob x (L.powMon z n)) (L.evGlob x (L.powMon z m)) ↔
      ∀ i, x ∈ (D i).support → n.toAdd i = m.toAdd i := by
  rw [L.pow_eval, L.pow_eval]
  have d k l := (h.sncAt x).monomial_dvd (fun i => hz i x) k l
  exact ⟨fun a _ hi => le_antisymm ((d _ _).mp a.dvd _ hi) ((d _ _).mp a.dvd' _ hi),
    fun e => associated_of_span_local (le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr ((d _ _).mpr fun _ hi => (e _ hi).ge))
      (Ideal.span_singleton_le_span_singleton.mpr ((d _ _).mpr fun _ hi => (e _ hi).le)))⟩

include irr freeAt

private lemma pow_global (n : L.glob.M) : ∃ m, Associated (L.powMon z m) (L.glob.α n) := by
  choose k hk using L.pow_local z freeAt n
  have pick (i) : ∃ a : ℕ, ∀ x ∈ (D i).support, a = (k x).toAdd i := by
    by_cases he : ∃ y, y ∈ (D i).support
    · obtain ⟨y,hy⟩ := he
      refine ⟨(k y).toAdd i,fun x hx => ?_⟩
      obtain ⟨w,hw,p,q⟩ := overlap (irr i) hy hx
        (L.evGlob_eventually_associated _ _ _ (hk y))
        (L.evGlob_eventually_associated _ _ _ (hk x))
      exact (L.pow_assoc h z hz _ _ w).mp (p.trans q.symm) i hw
    · exact ⟨0, fun x hx => (he ⟨x,hx⟩).elim⟩
  choose a ha using pick
  let m : FreeM ι := .ofAdd (Finsupp.equivFunOnFinite.symm a)
  refine ⟨m,L.evGlob_associated _ _ (fun x => ?_) (fun x => ?_)⟩
  · rw [L.pow_eval]
    exact prod_mem (fun i _ => pow_mem ((h.sncAt x).generator_regular i (hz i x)) _)
  · exact ((L.pow_assoc h z hz m (k x) x).mpr (fun i hi => ha i x hi)).trans (hk x)

lemma strict_chartGlob (inj : L.log.Injective) : L.chartGlob.IsStrict := by
  intro x
  refine (L.comp_strict z freeAt x).of_comp_generated L.glob_log (fun n => ?_)
  obtain ⟨m,u,e⟩ := L.pow_global h irr z hz freeAt n
  refine ⟨m,u,L.glob_inj inj ?_⟩
  rw [map_mul, IsLog.α_unit]
  exact e.symm

end

section

variable {ι : Type} [Fintype ι] {X : Scheme.{0}}
    {D : ι → X.IdealSheafData}
    (irr : ∀ i, IsPreirreducible ((D i).support : Set X))
    (principal : ∀ i, ∃ s, (∀ x, X.RegAt x s) ∧ ∀ x, (D i).stalk x = Ideal.span {s x})
include irr principal

lemma strict_chartGlob_ofDivisors {S : Scheme} {f : X ⟶ S} (h : f.SNC D) :
    (ofDivisors D).chartGlob.IsStrict := by
  let L := ofDivisors D
  have gen (i) : ∃ z, ∀ x, (D i).stalk x = Ideal.span {L.evGlob x (L.glob.α z)} := by
    obtain ⟨s,hs,span⟩ := principal i
    obtain ⟨a,ha⟩ := L.realize_glob s hs
    obtain ⟨z,hz⟩ := (L.mem_glob (ofDivisors_injective D) a).mpr (fun x =>
      ⟨⟨s x, D i, mem_monomials D i, s, hs x, rfl, Eventually.of_forall span⟩, (ha x).symm⟩)
    exact ⟨z,fun x => by rw [hz, ha]; exact span x⟩
  choose z hz using gen
  exact L.strict_chartGlob h irr z hz
    (fun x => free_all (h.sncAt x) _ (fun i => hz i x)) (ofDivisors_injective D)

lemma strict_chartGlob_divisorial [DivisorFacts] {K : Type} [Field K]
    {f : X ⟶ Sp K} (h : f.SNC D) :
    (divisorial X {x | ∀ i, x ∉ (D i).support}).chartGlob.IsStrict := by
  have e := DivisorFacts.equal h
  have eq : divisorial X {x | ∀ i, x ∉ (D i).support} = ofDivisors D := by
    suffices ∀ {a b : PrelogSh.{0,0,0} X.𝒪} {u : a.IsLog} {v : b.IsLog},
      a = b → LogSch.mk X a u = LogSch.mk X b v from this e
    rintro _ _ _ _ rfl
    rfl
  rw [eq]
  exact strict_chartGlob_ofDivisors irr principal h

end

end OAI.NumberTheory.Transcendence.LogSch
