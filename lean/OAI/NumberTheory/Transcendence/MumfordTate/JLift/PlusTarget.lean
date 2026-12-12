module

import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageDepth

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageComparison
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusSpec

/-!
# A product target for patching

We will use integral elements upstairs, restricting in addition to the local
images of the old solution at small primes. This explicit target T will give
the desired openness and independence. It works for patching:

* its downstairs projection is in the image over F by the report's product property
  and the full independence of the old solution;
* on restriction to suitable extensions, the old solution lands in T with finite-index image.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open J Groups Matrix Filter Topology

variable {n : Type} [DecidableEq n] [Fintype n]
  (F K : IntermediateField ℚ ℂ) (r : Report n)

/-- Our starting data, including the old solution over K.
F denotes the component field. -/
structure Input where
  le : F ≤ K
  ρ : GK F →* GL n ZHat
  image : ImageDescription ρ r.cover r.b r.a r.rows
  s : GK K →* GL (Fin r.cover.m) AF
  cont : Continuous s
  mem x : s x ∈ r.cover.H.pts AF
  lift (x) (p : Nat.Primes) :
    r.cover.q (coords s p x) =
      rationalize p (localRep ρ p (Subgroup.inclusion (GK_antitone le) x))
  localProps : LocalProperties r.cover.H (coords s)
  full : FullProduct r.cover.H (coords s)

lemma continuous_coord (p : Nat.Primes) : Continuous (afCoord (n := n) p) :=
  continuous_GLmap _ (RestrictedProduct.continuous_eval _)

lemma af_ext {x y : GL n AF} (e : ∀ p, afCoord p x = afCoord p y) : x = y :=
  joint_af.gl e

namespace Input

variable {F K r} (D : Input F K r)
local notation "m" => Fin r.cover.m

abbrev point (p : Nat.Primes) : GK F →* GL n ℚ_[p] :=
  (rationalize p).comp (localRep D.ρ p)

include D

lemma good : r.cover.Good := D.image.good

lemma cmem (x) (p : Nat.Primes) : coords D.s p x ∈ r.cover.H.pts ℚ_[p] :=
  r.cover.H.map_mem _ (D.mem x)

def T : Subgroup (GL m AF) :=
  toAf.range ⊓ r.cover.H.group AF ⊓
    ⨅ p : Bad r.b, (coords D.s p).range.comap (afCoord p)

lemma mem_T {t : GL m AF} :
    t ∈ D.T ↔ t ∈ toAf.range ∧ t ∈ r.cover.H.pts AF ∧
      ∀ p : Nat.Primes, p.val ≤ r.b → afCoord p t ∈ Set.range (coords D.s p) := by
  simp only [T, Subgroup.mem_inf, Subgroup.mem_iInf, D.good.upstairs.af.mem,
    Subtype.forall, and_assoc]
  rfl

lemma Tmem (t : D.T) : t.1 ∈ r.cover.H.pts AF :=
  (D.mem_T.mp t.2).2.1

abbrev proj (p : Nat.Primes) : D.T →* GL m ℚ_[p] :=
  (afCoord p).comp D.T.subtype

lemma proj_mem (t : D.T) (p : Nat.Primes) : D.proj p t ∈ r.cover.H.pts ℚ_[p] :=
  r.cover.H.map_mem _ (D.Tmem t)

open scoped J.Adeles

attribute [local instance] matrix_compactSpace

lemma compact : CompactSpace D.T := by
  suffices IsCompact (SetLike.coe D.T) from isCompact_iff_compactSpace.mp this
  rw [T, Subgroup.coe_inf, Subgroup.coe_inf, D.good.upstairs.af.coe, Subgroup.coe_iInf]
  apply IsCompact.inter_right
  · exact (isCompact_range openEmbedding_toAf.continuous).inter_right r.cover.H.isClosed_pts
  · exact isClosed_iInter fun p => (D.full.compact p).isClosed.preimage (continuous_coord p)

/-- Which local elements are allowed. -/
def allowed (p : Nat.Primes) (x : GL m ℚ_[p]) : Prop :=
  x ∈ rationalize p '' r.cover.H.pts ℤ_[p] ∧
    (p.val ≤ r.b → x ∈ Set.range (coords D.s p))

lemma proj_allowed (p) (t : D.T) : D.allowed p (D.proj p t) := by
  rcases t with ⟨t, ht⟩
  obtain ⟨⟨u, rfl⟩, hu, range⟩ := D.mem_T.mp ht
  exact ⟨⟨u p, (Model.mem_toAf u).mp hu p, (eval_toAf p u).symm⟩, range p⟩

lemma realize (x : (p : Nat.Primes) → GL m ℚ_[p]) (hx : ∀ p, D.allowed p (x p)) :
    ∃ t : D.T, ∀ p, D.proj p t = x p := by
  choose u hu e using fun p => (hx p).1
  have eq (p) : afCoord p (toAf u) = x p := (eval_toAf p u).trans (e p)
  exact ⟨⟨toAf u, D.mem_T.mpr ⟨⟨_, rfl⟩, (Model.mem_toAf u).mpr hu,
    fun p hp => (eq p).symm ▸ (hx p).2 hp⟩⟩, eq⟩

lemma range_proj (p : Nat.Primes) (x : GL m ℚ_[p]) :
    x ∈ Set.range (D.proj p) ↔ D.allowed p x := by
  constructor
  · rintro ⟨t, rfl⟩; exact D.proj_allowed p t
  · intro hx
    let y := Function.update (fun q => D.proj q 1) p x
    have hy (q) : D.allowed q (y q) := by
      by_cases e : q = p
      · subst q; simpa [y]
      · rw [show y q = _ from Function.update_of_ne e _ _]
        exact D.proj_allowed q 1
    obtain ⟨t, et⟩ := D.realize y hy
    exact ⟨t, by simp [et, y]⟩

set_option backward.isDefEq.respectTransparency false in
lemma open_allowed (p : Nat.Primes) :
    IsOpen {x : r.cover.H.pts ℚ_[p] | D.allowed p x} := by
  simp only [allowed, Set.ofPred_and, Set.ofPred_forall]
  refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun _ => D.full.isOpen p)
  have h := (openEmbedding_rationalize (n := m) p).isOpen_range.preimage
    (continuous_subtype_val (p := r.cover.H.pts ℚ_[p]))
  convert! h using 1
  symm
  ext x
  constructor
  · rintro ⟨y, ey⟩
    exact ⟨y, (r.cover.H.map_mem_iff _ PadicInt.isOpenEmbedding_coe.injective).mp
      (ey.symm ▸ x.2), ey⟩
  · rintro ⟨y, -, ey⟩; exact ⟨y, ey⟩

/-- Full product properties for any solution having this target as image. -/
lemma full_of_onto {L : IntermediateField ℚ ℂ} {u : GK L →* GL m AF}
    (onto : Set.range u = D.T) :
    FullProduct r.cover.H (coords u) ∧
    (∀ p : Nat.Primes, r.b < p.val →
      Set.range (coords u p) = rationalize p '' r.cover.H.pts ℤ_[p]) := by
  have range (p : Nat.Primes) : Set.range (coords u p) = Set.range (D.proj p) := by
    change Set.range (afCoord p ∘ u) = Set.range (afCoord p ∘ Subtype.val)
    rw [Set.range_comp, Set.range_comp, onto, Subtype.range_val]

  have large (p : Nat.Primes) (hp : r.b < p.val) :
      Set.range (coords u p) = rationalize p '' r.cover.H.pts ℤ_[p] := by
    ext
    rw [range, D.range_proj]
    simp [ allowed, hp.not_ge]
  refine ⟨⟨fun p => ?_, fun p => ?_, ⟨_, large⟩, fun x hx => ?_⟩, large⟩
  · rw [range]
    have := D.compact
    exact isCompact_range ((continuous_coord p).comp continuous_subtype_val)
  · simp_rw [range, D.range_proj]
    exact D.open_allowed p
  · simp_rw [range, D.range_proj] at hx
    obtain ⟨t, ht⟩ := D.realize x hx
    obtain ⟨z, ez⟩ : t.1 ∈ Set.range u := onto.symm ▸ t.2
    exact ⟨z, fun p => (congrArg (afCoord p) ez).trans (ht p)⟩

lemma target_projects (t : D.T) :
    ∃ g : GK F, ∀ p, r.cover.q (D.proj p t) = D.point p g := by
  -- Match the small primes using the old solution with large coordinates set to 1.
  obtain ⟨g, hg⟩ := D.full.product
    (fun p => if p.val ≤ r.b then D.proj p t else 1)
    (fun p => by
      split
      · exact (D.proj_allowed p t).2 ‹_›
      · exact ⟨1, map_one _⟩)
  -- Match the large primes by the product property downstairs.
  choose x hx ex using fun p => (D.proj_allowed p t).1
  obtain ⟨g', hg'⟩ := D.image.product
    (fun p => if p.val ≤ r.b then 1 else r.cover.q (x p))
    (fun p hp => by rw [ite_eq_right hp.not_ge]; exact ⟨_, hx p, rfl⟩)
    (fun p hp => ite_eq_left hp)
  refine ⟨Subgroup.inclusion (GK_antitone D.le) g * g', fun p => ?_⟩
  rw [map_mul, show D.point p (Subgroup.inclusion (GK_antitone D.le) g) =
    r.cover.q (coords D.s p g) by exact (D.lift g p).symm, hg]
  change _ = _ * rationalize p (jointRep D.ρ g' p)
  rw [hg']
  beta_reduce
  split
  · rw [map_one, mul_one]
  · rw [(D.good.isHom_Qp p).q_one, one_mul, ← ex]
    exact (D.good.isHom_Zp p).q_map _ (hx p)

lemma old_nhds : ∀ᶠ t : D.T in 𝓝 1, t.1 ∈ D.s.range := by
  obtain ⟨d, large⟩ := D.full.full
  have small : ∀ᶠ t : D.T in 𝓝 1, ∀ p : Bad d, D.proj p t ∈ Set.range (coords D.s p) := by
    rw [eventually_all]
    intro p
    have cont : Continuous (D.proj p) := (continuous_coord p).comp continuous_subtype_val
    exact ((D.full.isOpen p).preimage (cont.subtype_mk fun t => D.proj_mem t p)).mem_nhds
      ⟨1, (map_one _).trans (map_one _).symm⟩
  filter_upwards [small] with t ht
  have all (p : Nat.Primes) : D.proj p t ∈ Set.range (coords D.s p) := by
    rcases le_or_gt p.val d with h | h
    · exact ht ⟨p, h⟩
    · exact large p h ▸ (D.proj_allowed p t).1
  obtain ⟨x, hx⟩ := D.full.product _ all
  exact ⟨x, af_ext hx⟩

def Lands {M : IntermediateField ℚ ℂ} (h : K ≤ M) : Prop :=
  ∀ x : GK M, D.s (Subgroup.inclusion (GK_antitone h) x) ∈ D.T

lemma find_lands [NumberField K] :
    ∃ M : IntermediateField ℚ ℂ, NumberField M ∧ IsGalois ℚ M ∧ ∃ h : K ≤ M, D.Lands h := by
  apply exists_galois_GK_subset' K (s := D.s ⁻¹' D.T)
  filter_upwards [((openEmbedding_toAf.isOpen_range).preimage D.cont).mem_nhds
    ⟨1, (map_one _).trans (map_one _).symm⟩] with x hx

  exact D.mem_T.mpr ⟨hx, D.mem x, fun _ _ => ⟨x, rfl⟩⟩

def restricted {M : IntermediateField ℚ ℂ} (h : K ≤ M) (lands : D.Lands h) :
    GK M →* D.T :=
  (D.s.comp (Subgroup.inclusion (GK_antitone h))).codRestrict D.T lands

lemma small_index {M : IntermediateField ℚ ℂ} [NumberField M] (h : K ≤ M) (lands : D.Lands h) :
    (D.restricted h lands).range.FiniteIndex := by
  let U := (D.restricted h lands).range.map D.T.subtype
  have op : IsOpen (SetLike.coe (U.comap D.s)) := by
    apply Subgroup.isOpen_mono (H₁ := (GK M).subgroupOf (GK K)) _ <|
      (isOpen_GK M).preimage continuous_subtype_val
    exact fun x hx => ⟨_, ⟨⟨_, hx⟩, rfl⟩, rfl⟩
  have near : ∀ᶠ t in 𝓝 (1 : GL m AF), t ∉ D.s '' (SetLike.coe (U.comap D.s))ᶜ := by
    refine (D.cont.isClosedMap _ op.isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, ex⟩
    exact hx (show D.s x ∈ U from ex.symm ▸ U.one_mem)

  have := D.compact
  refine Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_))
  filter_upwards [D.old_nhds, (continuous_subtype_val.tendsto (1 : D.T)).eventually near]
    with t ht hn
  obtain ⟨x, ex⟩ := ht
  obtain ⟨y, hy, ey⟩ : D.s x ∈ U := by
    by_contra hh
    exact hn ⟨x, hh, ex⟩
  exact (show y = t from Subtype.ext (ey.trans ex)) ▸ hy

/-! ### The fiber product -/

open Arith.Local

lemma kernel_pow {p : Nat.Primes} {x} (hx : x ∈ r.cover.Z ℚ_[p]) :
    x ^ (r.cover.Z ℂ).ncard = 1 := by
  obtain ⟨_, h⟩ := D.good.iso.powerCert
  have spec := h.padic p D.good.iso
  rw [← spec.eval_q hx.1]
  simp only [hx.2, spec.eval_one]

lemma central {p : Nat.Primes} {x y} (hx : x ∈ r.cover.Z ℚ_[p]) (hy : y ∈ r.cover.H.pts ℚ_[p]) :
    Commute x y :=
  Commute.of_map (GLmap_injective _ (stdEmb p).injective) <|
    D.good.iso.central ((D.good.isHom_Qp p).map_mem_Z _ hx) (r.cover.H.map_mem _ hy)

/-- Galois-adele fiber product. -/
def P : Subgroup (GK F × D.T) where
  carrier := {x | ∀ p, r.cover.q (D.proj p x.2) = D.point p x.1}
  one_mem' := fun p => by simp [(D.good.isHom_Qp p).q_one]
  mul_mem' := fun {x y} hx hy p => by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul,
      (D.good.isHom_Qp p).q_mul (D.proj_mem _ _) (D.proj_mem _ _), hx p, hy p]
  inv_mem' := fun {x} hx p => by
    rw [Prod.fst_inv, Prod.snd_inv, map_inv, map_inv, (D.good.isHom_Qp p).q_inv (D.proj_mem _ _), hx p]

def a : D.P →* GQ :=
  (GK F).subtype.comp ((MonoidHom.fst _ _).comp D.P.subtype)

def b : D.P →* D.T := (MonoidHom.snd _ _).comp D.P.subtype

lemma a_mem (x) : D.a x ∈ GK F := x.1.1.2

lemma surj : Function.Surjective D.b := by
  intro t
  obtain ⟨g, hg⟩ := D.target_projects t
  exact ⟨⟨(g, t), hg⟩, rfl⟩

def atPrime (p : Nat.Primes) : D.P →* GL m ℚ_[p] :=
  (D.proj p).comp D.b

lemma at_mem (x) (p : Nat.Primes) : D.atPrime p x ∈ r.cover.H.pts ℚ_[p] :=
  D.proj_mem _ _

lemma at_eq (x) (p : Nat.Primes) :
    r.cover.q (D.atPrime p x) = D.point p ⟨D.a x, D.a_mem x⟩ :=
  x.2 p

lemma into_Z {x} (hx : D.a x = 1) (p : Nat.Primes) : D.atPrime p x ∈ r.cover.Z ℚ_[p] :=
  ⟨D.at_mem x p, by rw [D.at_eq, show (⟨D.a x, D.a_mem x⟩ : GK F) = 1 from Subtype.ext hx, map_one]⟩

lemma joint {x y} (ha : D.a x = D.a y) (e : ∀ p, D.atPrime p x = D.atPrime p y) : x = y :=
  Subtype.ext (Prod.ext (Subtype.ext ha) (Subtype.ext (af_ext e)))

lemma central_ker {x} (hx : D.a x = 1) (y : D.P) : Commute x y := by
  refine D.joint (by simp [hx]) (fun p => ?_)
  rw [map_mul, map_mul]
  exact (D.central (D.into_Z hx p) (D.at_mem y p)).eq

lemma torsion {x} (hx : D.a x = 1) : IsOfFinOrder x := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, D.good.iso.order_pos,
    D.joint (by simp [hx]) (fun p => ?_)⟩
  rw [map_pow, map_one]
  exact D.kernel_pow (D.into_Z hx p)

variable {M : IntermediateField ℚ ℂ} (h : K ≤ M) (lands : D.Lands h)

/-- Old solution graph. -/
def solution : GK M →* D.P :=
  ((Subgroup.inclusion (GK_antitone (D.le.trans h))).prod
    (D.restricted h lands)).codRestrict D.P (fun _ p => D.lift _ p)

lemma a_solution (x) : D.a (D.solution h lands x) = x.val := rfl

lemma at_solution (x) (p) :
    D.atPrime p (D.solution h lands x) = coords D.s p (Subgroup.inclusion (GK_antitone h) x) := rfl

lemma map_a_solution : (D.solution h lands).range.map D.a = GK M := by
  rw [← MonoidHom.range_comp]
  exact (GK M).range_subtype

lemma map_b_solution [NumberField M] : ((D.solution h lands).range.map D.b).FiniteIndex := by
  rw [← MonoidHom.range_comp]
  exact D.small_index h lands

end Input
end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
