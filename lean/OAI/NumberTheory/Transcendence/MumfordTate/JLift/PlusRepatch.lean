module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusTarget
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusLocalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusPatch
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Hermite

/-!
# Constructing a new solution with full image

To apply patching we need to ensure normality of the old graph S.
Though a priori conjugation in P yields discrepancies in the (typically infinite!)
product of central kernels, we will regain normality after restricting just once:
the local conditions pin down solutions on inertia outside finitely many primes,
so that Hermite applies.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open J Groups Matrix Filter Topology Arith.Local Deep
open scoped J.Adeles

variable {n : Type} [DecidableEq n] [Fintype n]

local notation "gm" => GeneralLinearGroup.map

/-- Standard representation in another basis. -/
def inFrame (H : Model n) {p : Nat.Primes} (t : GL n ℚ_[p]) : AlgRep H p n where
  funAt R _ _ := MulAut.conj (gm (algebraMap ℚ_[p] R) t)
  mul _ _ := map_mul _ _ _
  natural {R S} _ _ _ _ f _ _ := by
    have e : f.toRingHom.comp (algebraMap ℚ_[p] R) = algebraMap ℚ_[p] S :=
      RingHom.ext f.commutes
    rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, ← e]
    rfl

public lemma period_restrict {p : Nat.Primes} {B : Subalgebra ℚ_[p] (BD p)}
    {H K : Subgroup (GQp p)} {f : H → GL n ℚ_[p]} (hf : BTrivial B f)
    (le : K ≤ H) {g : K → GL n ℚ_[p]} (eq : ∀ x, g x = f (Subgroup.inclusion le x)) :
    BTrivial B g := by
  obtain ⟨z, hz, e⟩ := hf
  exact ⟨z, hz, fun x => by rw [eq]; exact e _⟩

namespace Input

variable {F K M : IntermediateField ℚ ℂ} {r : Report n} (D : Input F K r)
local notation "m" => Fin r.cover.m

lemma coord_cont (p) : Continuous (coords D.s p) :=
  (continuous_coord p).comp D.cont

lemma continuous_conjNormal {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S T : Subgroup G} [S.Normal] (h : S ≤ T) (g : G) :
    Continuous ((Subgroup.inclusion h).comp (MulAut.conjNormal g).toMonoidHom) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-! Twist by an element of P: conjugate both the source (normal by our
choice of field) and the lift. -/

section Twist

variable (h : K ≤ M) (lands : D.Lands h) [(GK M).Normal]

def twist (x : D.P) : GK M →* D.P :=
  (MulAut.conj x).toMonoidHom.comp ((D.solution h lands).comp
    (MulAut.conjNormal (D.a x)⁻¹).toMonoidHom)

local notation "τ" => D.twist h lands

lemma a_twist (x) (g) : D.a (τ x g) = g.val := by
  change D.a (x * D.solution _ _ _ * x⁻¹) = _
  rw [map_mul, map_mul, map_inv D.a, D.a_solution]
  change D.a x * ((D.a x)⁻¹ * g.val * (D.a x)⁻¹⁻¹) * _ = _
  rw [inv_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]

def twisted (x : D.P) (p : Nat.Primes) : GK M →* GL m ℚ_[p] :=
  (D.atPrime p).comp (τ x)

local notation "ψ" => D.twisted h lands

lemma compare (p) (x y) (g) :
    r.cover.q (ψ x p g) = r.cover.q (ψ y p g) := by
  change r.cover.q (D.atPrime p _) = r.cover.q (D.atPrime p _)
  simp only [D.at_eq, D.a_twist]

def adjust (x : D.P) : GK M →* GK K :=
  (Subgroup.inclusion (GK_antitone h)).comp (MulAut.conjNormal (D.a x)⁻¹).toMonoidHom

lemma twisted_eq (x p g) :
    ψ x p g = D.atPrime p x * coords D.s p (D.adjust h x g) * (D.atPrime p x)⁻¹ := by
  change D.atPrime p (x * D.solution _ _ _ * x⁻¹) = _
  rw [map_mul, map_mul, map_inv (D.atPrime p), D.at_solution]
  rfl

lemma twisted_cont (x p) : Continuous (ψ x p) := by
  have adj : Continuous (D.adjust h x) :=
    continuous_conjNormal (GK_antitone h) (D.a x)⁻¹
  rw [show ⇑(ψ x p) = _ from funext (D.twisted_eq h lands x p)]
  exact (continuous_const.mul ((D.coord_cont p).comp adj)).mul continuous_const

lemma adjust_local {ℓ : Nat.Primes} (x : D.P) (ι : qbar →+* Qpbar ℓ)
    (g : localGal M ι) :
    (D.adjust h x (resK M ι g)).val = resQ (ι.comp (D.a x).toRingHom) g := by
  change _ * _ * (D.a x)⁻¹⁻¹ = _
  rw [inv_inv, resQ_pre]
  rfl

-- A twist also has semistable periods: change place and frame.
lemma semi (p : Nat.Primes) (x : D.P) (ι : qbar →+* Qpbar p) :
    BTrivial (BS p) ((ψ x p).comp (resK M ι)) := by
  let j := ι.comp (D.a x).toRingHom
  have le : localGal M ι ≤ localGal K j := by
    intro g hg
    change resQ j g ∈ GK K
    exact D.adjust_local h x ι ⟨g, hg⟩ ▸ (D.adjust h x (resK M ι ⟨g, hg⟩)).prop
  refine period_restrict (D.localProps.semistable p j _ (inFrame _ (D.atPrime p x))) le ?_
  intro g
  rw [MonoidHom.comp_apply, D.twisted_eq]
  rw [show D.adjust h x (resK M ι g) = resK K j (Subgroup.inclusion le g)
    from Subtype.ext (D.adjust_local h x ι g)]
  rfl

def equalizer (x y : D.P) (p : Nat.Primes) : Subgroup (GK M) :=
  (ψ x p).eqLocus (ψ y p)

local notation "E" => D.equalizer h lands

-- Inertial agreement of all the twists outside finitely many places.
lemma local_match [NumberField M] (transfer : ∀ p, TransferAt r.cover p) :
    ∃ d : ℕ, ∀ x y p, ∀ ℓ : Nat.Primes, d < ℓ.val → ∀ ι : qbar →+* Qpbar ℓ,
      ∀ g : localGal M ι, g.val ∈ inertia ℓ → resK M ι g ∈ E x y p := by
  obtain ⟨d, hd⟩ := D.localProps.unramified
  refine ⟨d, fun x y p ℓ bound ι g hg => ?_⟩
  by_cases hp : p = ℓ
  · subst ℓ
    have ct z : Continuous ((ψ z p).comp (resK M ι)) :=
      (D.twisted_cont h lands z p).comp (continuous_resK M ι)
    have mem z g : ((ψ z p).comp (resK M ι)) g ∈ r.cover.H.pts ℚ_[p] :=
      D.at_mem (τ z (resK M ι g)) p
    exact (transfer p).unique (isOpen_localGal M ι) _ _
      (mem x) (mem y) (ct x) (ct y)
      (fun g => D.compare h lands p x y (resK M ι g)) (D.semi h lands p x ι) (D.semi h lands p y ι)
      g hg
  · have trivial z : ψ z p (resK M ι g) = 1 := by
      rw [D.twisted_eq, hd p ℓ hp bound (ι.comp (D.a z).toRingHom), mul_one, mul_inv_cancel]
      exact ⟨g, hg, (D.adjust_local h z ι g).symm⟩
    exact (trivial x).trans (trivial y).symm

-- Cosets of the equalizer inject into the finite kernel over ℂ.
lemma bounded (x y : D.P) (p : Nat.Primes) :
    IsOpen (SetLike.coe (E x y p)) ∧ (E x y p).index ≤ Nat.card (r.cover.Z ℂ) := by
  let δ (g : GK M) : r.cover.Z ℂ :=
    ⟨gm (stdEmb p) (ψ x p g * (ψ y p g)⁻¹), by
      apply (D.good.isHom_Qp p).map_mem_Z
      change D.atPrime p (τ x g) * (D.atPrime p (τ y g))⁻¹ ∈ _
      rw [← map_inv, ← map_mul]
      exact D.into_Z (by rw [map_mul, map_inv, D.a_twist, D.a_twist, mul_inv_cancel]) p⟩
  let f (c : GK M ⧸ E x y p) := δ c.out
  have inj : Function.Injective f := by
    intro c c' eq
    rw [← c.out_eq, ← c'.out_eq]
    apply QuotientGroup.eq.mpr
    change ψ x p _ = ψ y p _
    have e := GLmap_injective _ (stdEmb p).injective (congrArg Subtype.val eq)
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_assoc,
      inv_mul_cancel, mul_one]
  have := D.good.iso.finite.to_subtype
  have : (E x y p).FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_injective _ inj)
  refine ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_, Nat.card_le_card_of_injective _ inj⟩
  exact isClosed_eq (D.twisted_cont h lands x p) (D.twisted_cont h lands y p)

-- Thus by Hermite, all twists agree on a single open subgroup!
lemma shrink [Arith.Hermite] [NumberField M] (transfer : ∀ p, TransferAt r.cover p) :
    ∃ (N : IntermediateField ℚ ℂ) (_ : NumberField N) (_ : IsGalois ℚ N) (le : M ≤ N),
      ∀ g : GK N, ∀ x : D.P, τ x (Subgroup.inclusion (GK_antitone le) g) =
        D.solution h lands (Subgroup.inclusion (GK_antitone le) g) := by
  obtain ⟨d, match_ok⟩ := D.local_match h lands transfer
  have herm := Arith.Hermite.finite M d (Nat.card (r.cover.Z ℂ))
  generalize hs : {U | _} = s at herm
  have near : ∀ᶠ g : GK M in 𝓝 1, ∀ U ∈ s, g ∈ U := by
    rw [eventually_all_finite herm]
    rw [← hs]
    exact fun U hU => hU.1.mem_nhds U.one_mem
  obtain ⟨N, nf, gal, le, good⟩ := exists_galois_GK_subset' M near
  refine ⟨N, nf, gal, le, fun g x => ?_⟩
  have e (z) : τ 1 z = D.solution h lands z := by
    simp [twist]
  rw [← e]
  refine D.joint (by rw [D.a_twist, D.a_twist]) fun p => ?_
  change Subgroup.inclusion (GK_antitone le) g ∈ E x 1 p
  apply good
  rw [← hs]
  have := D.bounded h lands x 1 p
  exact ⟨this.1, this.2, match_ok x 1 p⟩

end Twist

-- This gives the required normality of the graph after restriction.
lemma normalized [Arith.Hermite] [NumberField K] (transfer : ∀ p, TransferAt r.cover p) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (lands : D.Lands h),
      (D.solution h lands).range.Normal := by
  obtain ⟨M, _, _, h, lands⟩ := D.find_lands
  obtain ⟨N, _, _, le, good⟩ := D.shrink h lands transfer
  let i := Subgroup.inclusion (GK_antitone le)
  refine ⟨N, inferInstance, h.trans le, fun g => lands (i g), ⟨?_⟩⟩
  rintro _ ⟨g, rfl⟩ x
  let z := MulAut.conjNormal (D.a x) g
  refine ⟨z, ?_⟩
  change D.solution h lands (i z) = x * D.solution h lands (i g) * x⁻¹
  rw [← good z x]
  change x * D.solution h lands (MulAut.conjNormal (D.a x)⁻¹ (i z)) * x⁻¹ = _
  rw [show i z = MulAut.conjNormal (D.a x) (i g) from rfl, map_inv]
  simp

lemma patch_data [NumberField M] (h : K ≤ M) (lands : D.Lands h) :
    Patching.Data D.a D.b (D.solution h lands).range := by
  refine ⟨D.surj, by rw [D.map_a_solution]; exact isOpen_GK M, D.map_b_solution h lands,
    fun _ hx y _ => D.central_ker hx y, fun _ hx => D.torsion hx, ?_⟩
  obtain ⟨d, good⟩ := D.localProps.unramified
  have support (p ℓ : Nat.Primes) (bound : d < ℓ.val) (ne : p ≠ ℓ)
      (x) (hx : x ∈ (D.solution h lands).range)
      (ix : D.a x ∈ Patching.inertia ℓ) : D.atPrime p x = 1 := by
    obtain ⟨g, rfl⟩ := hx
    obtain ⟨ι, i, hi, e⟩ := ix
    rw [D.at_solution, good p ℓ ne bound ι]
    exact ⟨i, hi, e⟩
  refine ⟨d, fun ℓ q hℓ hq ne x hx y hy ix iy => Subtype.ext (af_ext fun p => ?_)⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  change D.atPrime p x * D.atPrime p y = D.atPrime p y * D.atPrime p x
  by_cases hp : p = ℓ
  · subst ℓ; rw [support p q hq ne y hy iy, mul_one, one_mul]
  · rw [support p ℓ hℓ hp x hx ix, mul_one, one_mul]

variable {L N : IntermediateField ℚ ℂ}

/-- A patched solution over L; it agrees with the old solution on the
open subgroup for N, in particular on inertia. -/
public structure Patched (le : F ≤ L) (kn : K ≤ N) (ln : L ≤ N)
    (u : GK L →* GL m AF) : Prop where
  onto : Set.range u = D.T
  lifts (p : Nat.Primes) (x) :
    r.cover.q (coords u p x) = D.point p (Subgroup.inclusion (GK_antitone le) x)
  agrees (x : GK N) :
    u (Subgroup.inclusion (GK_antitone ln) x) = D.s (Subgroup.inclusion (GK_antitone kn) x)
  contains : ∀ x ∈ GK L, Patching.LocalElement x → x ∈ GK N

public theorem repatch [Arith.Hermite] [NumberField K] [NumberField F]
    (transfer : ∀ p, TransferAt r.cover p) (aux : AuxSym) :
    ∃ (L N : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : NumberField N)
      (le : F ≤ L) (kn : K ≤ N) (ln : L ≤ N) (u : GK L →* GL m AF),
      D.Patched le kn ln u := by
  -- Apply patching. Recover the tower of fields and representations.
  obtain ⟨M, _, h, lands, _⟩ := D.normalized transfer
  have uniq : ∀ x ∈ (D.solution h lands).range, D.a x = 1 → x = 1 := by
    rintro _ ⟨g, rfl⟩ e
    rw [show g = 1 from Subtype.ext e, map_one]
  obtain ⟨L, N, _, _, ln, f, a, onto, agree, local_ok⟩ :=
    Patching.graph aux (D.patch_data h lands) uniq

  have le : F ≤ L := by
    refine (GK_le_iff _ _).mp fun x hx => ?_
    exact (show _ = x from a ⟨x, hx⟩) ▸ D.a_mem _
  have mn : M ≤ N := by
    refine (GK_le_iff _ _).mp fun x hx => ?_
    rw [← D.map_a_solution h lands]
    exact ⟨_, agree ⟨x, GK_antitone ln hx⟩ hx, a _⟩
  refine ⟨L, N, inferInstance, inferInstance, le, h.trans mn, ln, D.T.subtype.comp (D.b.comp f),
    ?_, ?_, ?_, local_ok⟩
  · change Set.range (Subtype.val ∘ (D.b ∘ f)) = _
    rw [Set.range_comp, onto.range_eq, Set.image_univ, Subtype.range_val]
  · intro p x
    change r.cover.q (D.atPrime p (f x)) = _
    rw [D.at_eq]
    exact congrArg _ (Subtype.ext (a x))
  · intro x
    let y := Subgroup.inclusion (GK_antitone ln) x
    change (D.b (f y)).val = _
    obtain ⟨g, e⟩ := agree y x.prop
    have gx : g.val = x.val := by rw [← D.a_solution h lands, e, a]; rfl
    rw [← e, show g = Subgroup.inclusion (GK_antitone mn) x from Subtype.ext gx]
    rfl

namespace Patched
public section

variable {D}
variable {le : F ≤ L} {kn : K ≤ N} {ln : L ≤ N} {u : GK L →* GL (Fin r.cover.m) AF}
  (patt : D.Patched le kn ln u)
include patt

lemma totally_complex [NumberField K] [NumberField L] (t : NumberField.IsTotallyComplex K) :
    NumberField.IsTotallyComplex L := by
  refine (Arith.totallyComplex_iff_archConj _).mpr fun g hg =>
    (Arith.totallyComplex_iff_archConj _).mp t g ?_
  exact GK_antitone kn (patt.contains _ hg (.inr (.inl ⟨g, rfl⟩)))

lemma cont [NumberField N] : Continuous u := by
  apply continuous_of_continuousAt_one
  let s := {x : GK L | x.val ∈ GK N}
  have one : (1 : GK L) ∈ s := (GK N).one_mem
  refine ContinuousWithinAt.continuousAt (s := s) ?_
    (((isOpen_GK N).preimage continuous_subtype_val).mem_nhds one)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ one]
  have c : Continuous (fun x : s => (⟨x.val.val, GK_antitone kn x.prop⟩ : GK K)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ((D.cont.comp c).congr (fun x => (patt.agrees ⟨_, x.prop⟩).symm)).continuousAt

lemma mem (x) : u x ∈ r.cover.H.pts AF :=
  (D.mem_T.mp (show u x ∈ SetLike.coe D.T from patt.onto ▸ ⟨_, rfl⟩)).2.1

lemma coord_mem (p : Nat.Primes) (x) : coords u p x ∈ r.cover.H.pts ℚ_[p] :=
  r.cover.H.map_mem _ (patt.mem x)

lemma semistable [NumberField N] (p : Nat.Primes) (transfer : TransferAt r.cover p)
    (ι : qbar →+* Qpbar p) :
    PeriodProperty r.cover.H (BS p) ((coords u p).comp (resK L ι)) := by
  refine transfer.descend (isOpen_localGal N ι) (localGal_antitone ι ln) ?_
    _ (fun x => patt.coord_mem p (resK L ι x)) ?_
  · rintro g ⟨hg, ig⟩
    exact patt.contains (resQ ι g) hg (.inr (.inr ⟨p, ι, g, ig, rfl⟩))
  · intro _ _ _ f
    refine period_restrict (D.localProps.semistable p ι _ f) (localGal_antitone ι kn) ?_
    intro g
    exact congrArg (f.funAt ℚ_[p] ∘ afCoord p) (patt.agrees (resK N ι g))

lemma unipotent (p ℓ : Nat.Primes) (ne : p ≠ ℓ) (ι : qbar →+* Qpbar ℓ)
    (x : GK L) (hx : x ∈ J.inertiaAt L ι) : IsNilpotent ((coords u p x).val - 1) := by
  let y : GK N := ⟨x.val, patt.contains _ x.prop (.inr (.inr ⟨ℓ, ι, hx⟩))⟩
  have e : coords u p x =
      coords D.s p (Subgroup.inclusion (GK_antitone kn) y) :=
    congrArg (afCoord p) (patt.agrees y)
  rw [e]
  exact D.localProps.unipotent p ℓ ne ι _ hx

end
end Patched
end Input

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
