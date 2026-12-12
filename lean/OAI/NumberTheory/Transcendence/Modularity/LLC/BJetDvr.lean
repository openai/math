module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BJet
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular


@[expose] public section
noncomputable section

open IsLocalRing

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.JetDvr

universe u
variable {R : Type u} [CommRing R]
section
variable [IsLocalRing R]

/-- A transverse trait, i.e. a DVR quotient. -/
structure Trait (R : Type u) [CommRing R] where
  ring : Type u
  [instRing : CommRing ring]
  [instDomain : IsDomain ring]
  [instDvr : IsDiscreteValuationRing ring]
  map : R →+* ring
  onto : Function.Surjective map

namespace Trait

attribute [instance] instRing instDomain instDvr

instance (T : Trait R) : IsLocalHom T.map := .of_surjective _ T.onto

theorem map_max (T : Trait R) :
    (maximalIdeal R).map T.map = maximalIdeal T.ring :=
  map_maximalIdeal_of_surjective _ T.onto

def vanishes (T : Trait R) (s : ℕ) (f : R) : Prop :=
  T.map f ∈ maximalIdeal T.ring ^ s

lemma vanishes_iff (T : Trait R) (s : ℕ) (f : R) :
    T.vanishes s f ↔ f ∈ maximalIdeal R ^ s ⊔ RingHom.ker T.map := by
  rw [vanishes, ← map_max, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ T.onto]
  rfl

end Trait

private lemma pair_image {S : Type*} [CommRing S] [IsLocalRing S]
    (p : R →+* S) (hs : Function.Surjective p)
    {x y : R} (e : Ideal.span {x,y} = maximalIdeal R) (hx : p x = 0) :
    maximalIdeal S = Ideal.span {p y} := by
  rw [← map_maximalIdeal_of_surjective _ hs, ← e, Ideal.map_span]
  rw [Set.image_insert_eq, Set.image_singleton, hx, Ideal.span_insert]
  simp

lemma Trait.vanishes_of_pair (T : Trait R) {x y : R}
    (e : Ideal.span {x,y} = maximalIdeal R) (hx : T.map x = 0)
    {s : ℕ} {f : R} (hf : T.vanishes (s+1) (y * f)) :
    T.vanishes s f := by
  have h := pair_image _ T.onto e hx
  have nz : T.map y ≠ 0 := by
    intro hy
    apply IsDiscreteValuationRing.not_isField T.ring <| isField_iff_maximalIdeal_eq.mpr ?_
    simp [h, hy]
  rw [vanishes, h, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf ⊢
  rwa [map_mul, pow_succ', mul_dvd_mul_iff_left nz] at hf

private theorem detect {ι : Type*} (x : ι → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (pair : Pairwise fun i j => Ideal.span {x i, x j} = maximalIdeal R)
    (T : ι → Trait R) (ker : ∀ i, RingHom.ker (T i).map = Ideal.span {x i})
    (s : ℕ) (f : R) (h : {i | (T i).vanishes s f}.Infinite) :
    f ∈ maximalIdeal R ^ s := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    obtain ⟨i, hi⟩ := h.nonempty
    rw [Set.mem_ofPred, Trait.vanishes_iff, ker, Submodule.mem_sup] at hi
    obtain ⟨a,ha,b,hb,rfl⟩ := hi
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine add_mem ha ?_
    rw [pow_succ']
    refine Ideal.mul_mem_mul (hx _) (ih c ((h.sdiff (Set.finite_singleton i)).mono ?_))
    rintro j ⟨hj, hji⟩
    rw [Set.mem_ofPred, Trait.vanishes_iff] at hj
    apply Trait.vanishes_of_pair _ (pair (show j ≠ i from hji))
    · rw [← RingHom.mem_ker, ker]
      exact Ideal.mem_span_singleton_self _
    · rw [Trait.vanishes_iff]
      simpa using sub_mem hj (Submodule.mem_sup_left ha)

omit [IsLocalRing R] in
private lemma span_singleton (x : R) :
    (Ideal.span {x}).spanFinrank ≤ 1 := by
  simpa using! Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton x)

lemma exists_trait [IsNoetherianRing R] (hd : (2 : ℕ∞) ≤ (maximalIdeal R).height)
    {x y : R} (e : Ideal.span {x,y} = maximalIdeal R) :
    ∃ T : Trait R, RingHom.ker T.map = Ideal.span {x} := by
  let I := Ideal.span {x}
  let S := R ⧸ I
  let p := Ideal.Quotient.mk I
  have ker : RingHom.ker p = I := Ideal.mk_ker
  have surj : Function.Surjective p := Ideal.Quotient.mk_surjective
  have le : I ≤ maximalIdeal R := by rw [← e]; exact Ideal.span_mono (by simp)
  have : IsLocalRing S := quotient_of_ne_top I (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' le)
  have hS : 1 ≤ (maximalIdeal S).height := by
    rw [← ENat.add_le_add_iff_right (k := 1) (by simp)]
    refine hd.trans ((height_le_height_add_spanFinrank p surj).trans
      (add_le_add le_rfl ?_))
    rw [ker]
    exact_mod_cast span_singleton x
  have hp : p x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he : (embeddingDim S : ℕ∞) ≤ 1 := by
    rw [embeddingDim_eq_spanFinrank, pair_image p surj e hp]
    exact_mod_cast span_singleton (p y)
  have : IsRegularLocalRing S := (regular_iff S).mpr
    (le_antisymm (height_le_embeddingDim _) (he.trans hS))
  have he' : embeddingDim S = 1 := by
    exact_mod_cast le_antisymm he (hS.trans (height_le_embeddingDim _))
  have nf : ¬ IsField S := by rw [← embeddingDim_eq_zero_iff, he']; simp
  have := IsRegularLocalRing.isDomain S
  have : IsDiscreteValuationRing S :=
    ((IsDiscreteValuationRing.TFAE S nf).out 1 6).mpr he'
  exact ⟨⟨S,p,surj⟩, ker⟩

lemma exists_family [IsNoetherianRing R] (he : embeddingDim R = 2) :
    ∃ x : ResidueField R → R,
      (∀ i, x i ∈ maximalIdeal R) ∧
        Pairwise fun i j => Ideal.span {x i, x j} = maximalIdeal R := by
  rw [embeddingDim_eq_spanFinrank, ← Submodule.FG.generators_ncard (maximalIdeal R).fg_of_isNoetherianRing,
    Set.ncard_eq_two] at he
  obtain ⟨y, z, _, e⟩ := he
  have pair : Ideal.span {y,z} = maximalIdeal R := by
    rw [← e]
    exact Submodule.span_generators _
  choose lift hl using (residue_surjective (R := R))
  let x (i : ResidueField R) : R := y + lift i * z
  have hx (i) : x i ∈ maximalIdeal R := by
    rw [← pair]
    exact add_mem (Ideal.subset_span (by simp))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  refine ⟨x, hx, fun i j ne => le_antisymm (Ideal.span_le.mpr (by simpa [Set.subset_def] using And.intro (hx i) (hx j))) ?_⟩
  let I := Ideal.span {x i, x j}
  have hi : x i ∈ I := Ideal.subset_span (by simp)
  have hj : x j ∈ I := Ideal.subset_span (by simp)
  have hu : IsUnit (lift i - lift j) := by
    rw [← isUnit_map_iff (residue R), map_sub, hl, hl, isUnit_iff_ne_zero, sub_ne_zero]
    exact ne
  have hz : z ∈ I := by
    have hd : (lift i - lift j) * z ∈ I := by
      simpa [sub_mul, x] using sub_mem hi hj
    rw [← one_mul z, ← hu.val_inv_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ hd
  have hy : y ∈ I := by simpa [x] using sub_mem hi (I.mul_mem_left (lift i) hz)
  rw [← pair]
  exact Ideal.span_le.mpr (by change _ ⊆ (I : Set R); simp [Set.subset_def,hy,hz])

end
variable [IsRegularLocalRing R] [Infinite (ResidueField R)]

/-- Transverse traits avoiding a divisor detect jets. -/
theorem jet_detect (hd : ringKrullDim R = 2) {d : R} (hne : d ≠ 0)
    (s : ℕ) (f : R)
    (hf : ∀ T : Trait R, T.map d ≠ 0 → T.vanishes s f) :
    f ∈ maximalIdeal R ^ s := by
  have he : embeddingDim R = 2 := by exact_mod_cast (IsRegularLocalRing.dim_eq R).symm.trans hd
  obtain ⟨x,hx,pair⟩ := exists_family he
  have hdim : (2 : ℕ∞) ≤ (maximalIdeal R).height := by
    rw [(regular_iff _).mp ‹_›, he]
    exact_mod_cast le_rfl
  have (i : ResidueField R) : ∃ T : Trait R, RingHom.ker T.map = Ideal.span {x i} :=
    let ⟨_, ne⟩ := exists_ne i
    exists_trait hdim (pair ne.symm)
  choose T ker using this
  have finite : {i | (T i).map d = 0}.Finite := by
    by_contra inf
    apply hne
    rw [← Ideal.mem_bot, ← (maximalIdeal R).iInf_pow_eq_bot_of_isLocalRing Ideal.IsPrime.ne_top']
    refine Ideal.mem_iInf.mpr fun s => detect x hx pair T ker s d (Set.Infinite.mono ?_ inf)
    intro i (hi : (T i).map d = 0)
    rw [Set.mem_ofPred, Trait.vanishes, hi]
    exact zero_mem _
  exact detect x hx pair T ker s f (finite.infinite_compl.mono fun i hi => hf (T i) hi)

theorem exists_avoid (hd : ringKrullDim R = 2) {d : R} (hne : d ≠ 0) :
    ∃ T : Trait R, T.map d ≠ 0 := by
  by_contra h
  have := jet_detect hd hne 1 (1 : R) (fun T hT => (h ⟨T,hT⟩).elim)
  simp at this

end OAI.NumberTheory.Transcendence.Modularity.LLC.JetDvr

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.JetDvr

open CategoryTheory AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- A mixed-characteristic DVR specialization. -/
structure Slice (p : X.pt K) where
  ring : Type u
  [instRing : CommRing ring]
  [instDomain : IsDomain ring]
  [instDvr : IsDiscreteValuationRing ring]
  [instChar : CharZero ring]
  pt : X.pt ring
  red : ring →+* K
  onto : Function.Surjective red
  spec : pt.map red = p

attribute [instance] Slice.instRing Slice.instDomain Slice.instDvr Slice.instChar

instance {p : X.pt K} (S : Slice p) : IsLocalHom S.red := .of_surjective _ S.onto

variable {q : ℕ} [Fact q.Prime] [CharP K q]

private lemma char_zero {R : Type u} [CommRing R] [IsDomain R]
    (red : R →+* K) (h : (q : R) ≠ 0) :
    CharZero R := by
  let c := ringChar R
  rcases CharP.char_is_prime_or_zero R c with hc|hc
  · have hz : (c : R) = 0 := CharP.cast_eq_zero _ c
    have : (c : K) = 0 := by simpa only [map_natCast,map_zero] using congrArg red hz
    have e : q = c := (Nat.prime_dvd_prime_iff_eq Fact.out hc).mp
      ((CharP.cast_eq_zero_iff K q c).mp this)
    exact (h (e.symm ▸ hz)).elim
  · have : CharP R 0 := hc ▸ (inferInstance : CharP R c)
    exact CharP.charP_to_charZero R

variable {x : X} {p : X.pt K}

private lemma reduction (T : Trait (X.Os x)) (hp : p.support = x)
    (surj : Function.Surjective (p.evalOs' x hp)) :
    ∃ red : T.ring →+* K, Function.Surjective red ∧
      ((X.ptOs x).map T.map).map red = p := by
  have ker : RingHom.ker T.map ≤ RingHom.ker (p.evalOs' x hp) := by
    intro r hr
    have := (map_maximalIdeal_le (p.evalOs' x hp)) (Ideal.mem_map_of_mem _
      (le_maximalIdeal (RingHom.ker_ne_top T.map) hr))
    rwa [maximalIdeal_eq_bot] at this
  let red := T.map.liftOfSurjective T.onto ⟨_, ker⟩
  have e : red.comp T.map = p.evalOs' x hp := by
    exact congrArg Subtype.val ((T.map.liftOfSurjective T.onto).symm_apply_apply _)
  refine ⟨red, fun z => ?_, ?_⟩
  · obtain ⟨r,rfl⟩ := surj z
    exact ⟨_, RingHom.congr_fun e r⟩
  · rw [Scheme.pt.map_map, e, Scheme.pt.ptOs_map_evalOs']

variable [Infinite K] [IsRegularLocalRing (X.Os x)]

omit [IsRegularLocalRing (X.Os x)] in
private lemma infiniteRes (hp : p.support = x)
    (surj : Function.Surjective (p.evalOs' x hp)) :
    Infinite (ResidueField (X.Os x)) :=
  Infinite.of_surjective (ResidueField.lift (p.evalOs' x hp)) (by
    intro z
    obtain ⟨r,rfl⟩ := surj z
    exact ⟨residue _ r, rfl⟩)

lemma nonempty_slice (hp : p.support = x)
    (hd : ringKrullDim (X.Os x) = 2) (hq : (q : X.Os x) ≠ 0)
    (surj : Function.Surjective (p.evalOs' x hp)) :
    Nonempty (Slice p) := by
  have := infiniteRes hp surj
  obtain ⟨T,hT⟩ := exists_avoid hd hq
  obtain ⟨red,onto,spec⟩ := reduction T hp surj
  rw [map_natCast] at hT
  have := char_zero red hT
  exact ⟨⟨_, _, red, onto, spec⟩⟩

open Jt

/-- At a point on an arithmetic surface, equality on jets can be
tested on mixed-characteristic traits, keeping residue field fixed. -/
theorem jetEq_of_slice (hp : p.support = x)
    (hd : ringKrullDim (X.Os x) = 2) (hq : (q : X.Os x) ≠ 0)
    (surj : Function.Surjective (p.evalOs' x hp))
    {f g : X ⟶ Y} (h : f x = g x) {s : ℕ}
    (test : ∀ S : Slice p, f.pt (trunc S.pt s) = g.pt (trunc S.pt s)) :
    JetEq f g x s := by
  have := infiniteRes hp surj
  rw [jetEq_iff_mapOs _ h rfl]
  intro a
  refine jet_detect hd hq s _ (fun T hT => ?_)
  obtain ⟨red,onto,spec⟩ := reduction T hp surj
  rw [map_natCast] at hT
  have := char_zero red hT
  let S : Slice p := ⟨_, _, red, onto, spec⟩
  have e := test S
  change f.pt (trunc ((X.ptOs x).map T.map) s) = g.pt (trunc ((X.ptOs x).map T.map) s) at e
  rw [← map_trunc _ _ le_rfl, Scheme.pt.pt_map, Scheme.pt.pt_map,
    ptOs_trunc _ _ _ _ h, ptOs_trunc _ _ _ _ rfl, Scheme.pt.map_map, Scheme.pt.map_map] at e
  rw [Trait.vanishes, map_sub, ← proj_eq]
  exact RingHom.congr_fun (Scheme.ptOs_map_injective _ e) a

end OAI.NumberTheory.Transcendence.Modularity.LLC.JetDvr
