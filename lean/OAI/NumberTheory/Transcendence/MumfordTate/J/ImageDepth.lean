module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.AdelicNodes
import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthLayers
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.Eff.Primes
import OAI.NumberTheory.Transcendence.Eff.ZMod
import OAI.NumberTheory.Transcendence.Eff.Matrix

/-!
# Independent layers

We search for one depth for all the bad primes. On each of them the
fullness test looks at a *projection*, thus automatically with full
slope dimension; powers allow us to separate the primes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Filter Topology Effective

lemma tuple_mem {ι : Type*} [DecidableEq ι]
    {X : ι → Type*} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    {H : Subgroup ((i : ι) → X i)} (hc : IsClosed (SetLike.coe H))
    {x : (i : ι) → X i} (h : ∀ i, Pi.mulSingle i (x i) ∈ H) : x ∈ H := by
  let f (s : Finset ι) (i) := if i ∈ s then x i else 1
  refine hc.mem_of_tendsto (show Tendsto f atTop (𝓝 x) from ?_) (Eventually.of_forall ?_)
  · exact tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr'
      ((eventually_ge_atTop ({i} : Finset ι)).mono fun s hs =>
        (ite_eq_left (hs (Finset.mem_singleton_self i))).symm)
  · intro s
    change f s ∈ H
    induction s using Finset.induction_on with
    | empty =>
      rw [show f ∅ = 1 from funext fun _ => ite_eq_right (Finset.notMem_empty _)]
      exact H.one_mem
    | @insert i s hi ih =>
      have : f (insert i s) = Pi.mulSingle i (x i) * f s := by
        ext j
        by_cases e : j = i
        · subst j; simp [f, hi]
        · simp [f,e]
      exact this ▸ H.mul_mem (h i) ih

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma depth_pow_tendsto (p : Nat.Primes) {x : GL n ℤ_[p]}
    (hx : x ∈ depth p n 1) (z : ZHat) (k : ℕ) (hz : z p = k) :
    Tendsto (fun m : ℕ => x ^ m) (comap Nat.cast (𝓝 z)) (𝓝 (x ^ k)) := by
  have h (a : ℕ) : x ^ (p.val ^ a) ∈ depth p n (a+1) := by
    induction a with
    | zero => simpa
    | succ a ih =>
      obtain ⟨_,h⟩ := (Depth.depth_iff_exists p).mp ih
      obtain ⟨_,he,-⟩ := h.step (by omega)
      rw [pow_succ, pow_mul]
      exact he.mem
  rw [← nhds_translation_mul_inv (x^k), tendsto_comap_iff, (depth_basis p n).tendsto_right_iff]
  intro a _
  have e := (ZHat.continuous_mod (p.val ^ a)).continuousAt (x := z)
  have hc : Tendsto (Nat.cast : ℕ → ZHat) (comap Nat.cast (𝓝 z)) _ := tendsto_comap
  filter_upwards [(e.tendsto.comp hc).eventually
    (show ∀ᶠ t in 𝓝 _, t = ZHat.mod (p.val ^ a) z from (by simp [nhds_discrete]))] with m hm
  change ZHat.mod _ (m : ZHat) = _ at hm
  rw [map_natCast, ZHat.mod_prime_pow, hz, map_natCast, ZMod.natCast_eq_natCast_iff] at hm
  have he : redPow p a x ^ (p.val ^ a) = 1 := by
    rw [← map_pow]
    exact depth_anti p n (Nat.le_succ _) (h a)
  change redPow p a (x ^ m * (x ^ k)⁻¹) = 1
  rw [map_mul, map_inv, map_pow, map_pow, pow_eq_pow_mod m he, pow_eq_pow_mod k he, hm,
    mul_inv_cancel]

lemma mulSingle_depth_mem {H : Subgroup (IntTuples n)}
    (hc : IsClosed (SetLike.coe H))
    {x} (hx : x ∈ H) (hd : ∀ p, x p ∈ depth p n 1) (p : Nat.Primes) :
    Pi.mulSingle p (x p) ∈ H := by
  let z : ZHat := Pi.single p 1
  have : (comap (Nat.cast : ℕ → ZHat) (𝓝 z)).NeBot :=
    comap_neBot fun _ ht => by
      obtain ⟨_,hs,k,rfl⟩ := mem_closure_iff_nhds.mp (ZHat.denseRange_natCast z) _ ht
      exact ⟨k,hs⟩
  refine hc.mem_of_tendsto (show Tendsto (fun m : ℕ => x ^ m)
    (comap Nat.cast (𝓝 z)) _ from tendsto_pi_nhds.mpr fun q => ?_)
    (Eventually.of_forall (H.pow_mem hx))
  by_cases h : q = p
  · subst q
    simpa using depth_pow_tendsto p (hd p) z 1 (by simp [z])
  · simpa [h] using depth_pow_tendsto q (hd q) z 0 (by simp [z,h])

variable {K : IntermediateField ℚ ℂ}

/-- Inertia generation implies appearance in isolation. -/
lemma inertia_mulSingle {r : GK K →* IntTuples n} (hr : Continuous r)
    (p : Nat.Primes)
    (hu : ∀ q, q ≠ p → ∀ g ∈ globalInertia K p, r g q = 1)
    {x : GL n ℤ_[p]}
    (hx : x ∈ closure ((fun g => r g p) '' (globalInertia K p))) :
    Pi.mulSingle p x ∈ Set.range r := by
  refine (isCompact_range hr).isClosed.preimage (continuous_mulSingle p)
    |>.closure_subset_iff.mpr ?_ hx
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨g,funext fun q => ?_⟩
  by_cases h : q = p
  · subst q; simp
  · simpa [h] using hu q h g hg

variable {G : Model n} {c : Cover G} {ρ : GK K →* GL n ZHat} {d b : ℕ}

lemma IsRep.continuous_joint (h : IsRep G ρ) : Continuous (jointRep ρ) :=
  continuous_pi h.continuous_localRep

lemma IsRep.closed_joint (h : IsRep G ρ) : IsClosed (Set.range (jointRep ρ)) :=
  (isCompact_range h.continuous_joint).isClosed

namespace Ready
variable (h : Ready c ρ d b)
include h

lemma goodSingle {p : Nat.Primes} (hp : b < p.val) {x} (hx : x ∈ c.star ℤ_[p]) :
    Pi.mulSingle p x ∈ Set.range (jointRep ρ) :=
  inertia_mulSingle h.rep.continuous_joint p (fun q hq _ hg => h.unram p hp q hq hg)
    ((h.generated p hp).symm ▸ hx)

lemma goodProduct (x : IntTuples n)
    (hg : ∀ p : Nat.Primes, b < p.val → x p ∈ c.star ℤ_[p])
    (he : ∀ p : Nat.Primes, p.val ≤ b → x p = 1) :
    x ∈ Set.range (jointRep ρ) := by
  refine tuple_mem (H := (jointRep ρ).range) h.rep.closed_joint (fun p => ?_)
  rcases lt_or_ge b p.val with hp | hp
  · exact h.goodSingle hp (hg p hp)
  · rw [he p hp, Pi.mulSingle_one]
    exact (jointRep ρ).range.one_mem

end Ready

/-- The remaining depth subgroup elements also occur in isolation. -/
def Sufficient (G : Model n) (ρ : GK K →* GL n ZHat) (b a : ℕ) : Prop :=
  ∀ p : Nat.Primes, p.val ≤ b → ∀ x ∈ G.group ℤ_[p] ⊓ depth p n a,
    Pi.mulSingle p x ∈ Set.range (jointRep ρ)

/-! ## The finite test -/

variable (ρ)

/-- Joint reduction. -/
def jointMod (k : ℕ) [NeZero k] : GK K →* GL n (ZMod k) :=
  (GeneralLinearGroup.map (ZHat.mod k)).comp ρ

lemma cast_jointMod {k l : ℕ} [NeZero k] [NeZero l] (h : l ∣ k) (σ) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod l)) (jointMod ρ k σ) = jointMod ρ l σ := by
  ext i j
  exact ZHat.cast_mod h _

lemma jointMod_prime_pow (p : Nat.Primes) (a σ) :
    jointMod ρ (p.val ^ a) σ = redPow p a (localRep ρ p σ) := by
  ext i j
  exact ZHat.mod_prime_pow p a _

private def levelImage (k : ℕ) [NeZero k] (p : Nat.Primes) : Subgroup (GL n ℤ_[p]) :=
  (jointMod ρ k).ker.map (localRep ρ p)

private def Test (d b k : ℕ) [NeZero k] (a : ℕ) : Prop :=
  2 ≤ a ∧ ∀ p : Bad b, layerIndex p.1 (levelImage ρ k p.1) a = p.1.val ^ d

variable {ρ} {P : Palette c} {k a : ℕ}

instance bad_finite : Finite (Bad b) :=
  Finite.of_injective (fun p : Bad b => (⟨p.1.val, p.2⟩ : Set.Iic b))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (Subtype.val (p := (· ∈ Set.Iic b))) e)))

private lemma test_eventually [NeZero k] (h : Ready c ρ d b) :
    ∀ᶠ a in atTop, Test ρ d b k a := by
  refine (eventually_ge_atTop 2).and (eventually_all.mpr fun p => ?_)
  rw [← (h.dim p.1).2,
    show slopeDim p.1 _ = slopeDim p.1 (levelImage ρ k p.1) from ?_]
  · exact layerIndex_eventually ..
  apply le_antisymm _ (slopeDim_mono _ (Subgroup.map_le_range ..))
  refine slopeDim_le_of_pow_mem _ (m := Nat.card (GL n (ZMod k))) Nat.card_pos.ne' ?_
  refine Eventually.of_forall ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_, MonoidHom.mem_ker.mpr (by rw [map_pow]; exact pow_card_eq_one'), map_pow _ _ _⟩

open Arith.Local

lemma Ready.star_of_color_one (h : Ready c ρ d b) (v : P.Valid b ρ)
    {σ : GK K} (hs : P.color ρ σ = P.color ρ 1)
    {p : Nat.Primes} (hp : b < p.val) :
    localRep ρ p σ ∈ c.star ℤ_[p] := by
  have hx := v.compatible σ p hp
  rw [hs] at hx
  have m := h.spreadAt.mod_good p hp
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  simpa using (m.boundary_eq_iff (h.rep.localRep_mem p 1)).mp
    (m.boundary_eq_of_mem (v.compatible 1 p hp ι) (hx ι))

private lemma test_sufficient [NeZero k] (h : Ready c ρ d b) (v : P.Valid b ρ)
    (hk : P.N ∣ k) (hk' : b.factorial ∣ k)
    (ht : Test ρ d b k a) : Sufficient G ρ b a := by
  intro p hp x hx
  have hx' : x ∈ levelImage ρ k p := by
    refine depth_full p (deep p ht.1) ?_ ?_ ?_ hx
    · have hc : Continuous (jointMod ρ k) :=
        (continuous_GLmap _ (ZHat.continuous_mod k)).comp h.rep.continuous
      exact ((isClosed_eq hc continuous_const).isCompact.image (h.rep.continuous_localRep p)).isClosed
    · rintro _ ⟨σ,-,rfl⟩
      exact G.pts_subset (h.rep.localRep_mem _ _)
    · rw [(h.dim p).1]
      exact (ht.2 ⟨p,hp⟩).ge
  obtain ⟨σ,hs,rfl⟩ := hx'
  change jointMod ρ k σ = 1 at hs
  have he : P.color ρ σ = P.color ρ 1 := by
    change P.paint (jointMod ρ P.N σ) = P.paint (jointMod ρ P.N 1)
    rw [← cast_jointMod ρ hk, hs, map_one, map_one]
  let y : IntTuples n := fun q => if b < q.val then jointRep ρ σ q else 1
  have hy := h.goodProduct y (fun q hq => by
      rw [show y q = _ from ite_eq_left hq]
      exact h.star_of_color_one v he hq)
    (fun _ hq => ite_eq_right (not_lt_of_ge hq))
  let z := y⁻¹ * jointRep ρ σ
  have hz : z ∈ (jointRep ρ).range :=
    (jointRep ρ).range.mul_mem ((jointRep ρ).range.inv_mem hy) ⟨σ, rfl⟩
  have hd (q : Nat.Primes) : z q ∈ depth q n 1 := by
    by_cases hq : b < q.val
    · simp [z,y,hq]
    simp only [z,y,Pi.mul_apply, Pi.inv_apply, ite_eq_right hq, inv_one, one_mul]
    change redPow q 1 (localRep ρ q σ) = 1
    have hdiv : q.val ^ 1 ∣ k := by
      rw [pow_one]
      exact dvd_trans (Nat.dvd_factorial q.prop.pos (le_of_not_gt hq)) hk'
    rw [← jointMod_prime_pow, ← cast_jointMod ρ hdiv, hs, map_one]
  rw [show localRep ρ p σ = z p from
    show jointRep ρ σ p = _ by simp [z,y,not_lt_of_ge hp]]
  exact mulSingle_depth_mem h.rep.closed_joint hz hd p

/-! ## Effective computation -/

private lemma can_index :
    Can (ALL (K : IntermediateField ℚ ℂ)
      (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (ρ : GK K →* GL n ZHat),
      finData n ⟶ₑ E.rhoData ρ ⟶ₑ
      INPUT (k : ℕ), ALL [NeZero k],
        INPUT p a, getE (layerIndex p (levelImage ρ k p) a)) := by
  eff_intro K n _ _ _ ρ _ inp k _ p a
  eff_obtain l hl := inp (k * p.val ^ (a+1))
  · eff
  rw [layerIndex_eq]
  let S := (levelImage ρ k p ⊓ depth p n a).map (redPow p (a+1))
  eff_have : getE (fun x => x ∈ S)
  · eff_intro x
    let M := k * p.val ^ (a+1)
    have hk : k ∣ M := dvd_mul_right ..
    have hq : p.val ^ (a+1) ∣ M := dvd_mul_left ..
    have hq' := dvd_trans (pow_dvd_pow p.val (Nat.le_succ a)) hq
    eff_via (∃ g ∈ l, GeneralLinearGroup.map (ZMod.castHom hk (ZMod k)) g = 1 ∧
      GeneralLinearGroup.map (ZMod.castHom hq' (ZMod (p.val ^ a))) g = 1 ∧
      GeneralLinearGroup.map (ZMod.castHom hq _) g = x)
    · eff
    · change (∀ A, _ ↔ ∃ σ, jointMod ρ M σ = A) at hl
      simp_rw [hl]
      refine propext ⟨?_, ?_⟩
      · rintro ⟨_,⟨σ,rfl⟩,h⟩
        rw [cast_jointMod, cast_jointMod, cast_jointMod,
          jointMod_prime_pow, jointMod_prime_pow] at h
        exact ⟨_, ⟨⟨σ,h.1,rfl⟩,h.2.1⟩,h.2.2⟩
      · rintro ⟨_, ⟨⟨σ,h,rfl⟩,hm⟩,he⟩
        refine ⟨_,⟨σ,rfl⟩,?_⟩
        rw [cast_jointMod, cast_jointMod, cast_jointMod,
          jointMod_prime_pow, jointMod_prime_pow]
        exact ⟨h,hm,he⟩
  eff_change getE (Nat.card {x // x ∈ S})
  eff

theorem can_sufficient :
    Can (ALL (K : IntermediateField ℚ ℂ)
      (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (ρ : GK K →* GL n ZHat) (G : Model n) (c : Cover G),
      finData n ⟶ₑ E.rhoData ρ ⟶ₑ
      INPUT (d b : ℕ) (P : Palette c), ALL (_ : Ready c ρ d b) (_ : P.Valid b ρ),
        FIND a, Sufficient G ρ b a) := by
  eff_intro K n _ _ _ ρ G c _ inp d b (P,inpP) h v
  let k := P.N * b.factorial
  have : NeZero k := ⟨mul_ne_zero P.nz (Nat.factorial_ne_zero b)⟩
  eff_have : getE k
  · eff_have := inpP eff_fst
    eff
  eff_obtain a ht : FIND a, Test ρ d b k a
  · eff_have : INPUT a, getE (Test ρ d b k a)
    · eff_intro a
      eff_have : INPUT (t : Fin (b+1)) (hp : Nat.Prime t),
          getE (layerIndex ⟨t,hp⟩ (levelImage ρ k ⟨t,hp⟩) a)
      · eff_intro t hp
        eff_apply can_index K n ρ k
        iterate 3 eff
        · eff_change getE t.val; eff
        · eff
      eff_via (2 ≤ a ∧ ∀ t : Fin (b+1), ∀ hp : Nat.Prime t,
        layerIndex ⟨t,hp⟩ (levelImage ρ k ⟨t,hp⟩) a = t.val ^ d)
      · eff
      · exact propext (and_congr_right' ⟨fun f p =>
          f ⟨p.1.val,Nat.lt_succ_of_le p.2⟩ p.1.prop,
          fun f t hp => f ⟨⟨t,hp⟩,Nat.le_of_lt_succ t.2⟩⟩)
    eff_search
    · exact (test_eventually h).exists
    all_goals eff
  eff_use a
  · eff
  · exact test_sufficient h v (dvd_mul_right ..) (dvd_mul_left ..) ht

end OAI.NumberTheory.Transcendence.MumfordTate.J
