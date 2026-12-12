module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GenerationSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameAssembly
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualGeneration
import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthPowers
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.Eff.Nonuniform

/-!
# Generation for a lift

* Given generation modulo p upstairs and integral generation downstairs,
  we get integral generation upstairs (by compactness and recovering
  the kernel).
* For residual generation we reuse the incidence proof in
  `MumfordTate.J.Residual`. Here tame row values are available directly
  in the inertia image upstairs: apply the same local criterion
  upstairs with labelled data on the lift.
* The samples used to ensure good relative position of the tame rows are
  available from low-degree density downstairs.

This gives `GenerationLift`; the bound is not needed to be effective,
but for convenience we reuse algorithms from `thm:J`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.GenerationLift

open Residual Arith.Local Filter Topology
open Matrix hiding one_zpow zpow_add inv_zpow zpow_mul'

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}
variable {p : Nat.Primes}

/-! ### Recovering the integral kernel -/

/-- Depth one congruence for an element reducing to the identity. -/
theorem depth_of_red {x : GL n ℤ_[p]} (hx : red p x = 1) :
    x ∈ depth p n 1 := by
  have h : Depth.red p x.val = Depth.red p 1 := by
    apply Matrix.map_injective (castFp (K := kbar p) p.val).injective
    exact congrArg Units.val (hx.trans (map_one (red p)).symm)
  rw [Depth.red_eq_iff, map_one] at h
  rwa [depth_iff, pow_one, ← Depth.small_iff]

theorem recover_coprime {I : Subgroup (GL n ℤ_[p])} {z y : GL n ℤ_[p]} (hy : y ∈ I)
    (he : red p y = red p z) (hc : Commute z y)
    {d : ℕ} (coprime : p.val.Coprime d) (hz : z ^ d = 1) :
    z ∈ I.topologicalClosure := by
  apply mem_closure_iff_nhds.mpr
  intro s hs
  have hs' : (z * ·) ⁻¹' s ∈ 𝓝 1 :=
    (continuous_const.mul continuous_id').continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨a, -, ha⟩ := (depth_basis p n).mem_iff.mp hs'

  obtain ⟨u, v, e⟩ := (coprime.pow_left a).isCoprime
  have ez : (z ^ p.val ^ a) ^ u = z := by
    have h := zpow_one z
    rwa [← e, zpow_add, zpow_mul', zpow_mul', zpow_natCast, zpow_natCast, hz, one_zpow, mul_one] at h

  have sm : z⁻¹ * y ∈ depth p n 1 :=
    depth_of_red (by rw [map_mul, map_inv, he, inv_mul_cancel])
  have sm' := (depth p n a).zpow_mem
    (depth_anti p n (Nat.le_add_left a 1) (depth_pow p le_rfl sm a)) u
  rw [hc.inv_left.mul_pow, (hc.inv_left.pow_pow ..).mul_zpow, inv_pow, inv_zpow, ez] at sm'
  exact ⟨_, by simpa only [Set.mem_preimage, mul_inv_cancel_left] using ha sm',
    I.zpow_mem (I.pow_mem hy _) u⟩

theorem red_mem_rp (hg : G.IsGroup (kbar p)) {x : GL n ℤ_[p]} (hx : x ∈ G.pts ℤ_[p]) :
    red p x ∈ rp p.val G :=
  (mem_rp _ hg).mpr ⟨G.map_mem _ hx, Cover.ModGood.red_fr x⟩

theorem recover_kernel (hc : c.ModGood p)
    {I : Subgroup (GL (Fin c.m) ℤ_[p])} (hi : I.carrier ⊆ c.H.pts ℤ_[p])
    (full : rp p.val c.H ≤ I.map (red p))
    {z} (hz : z ∈ c.Z ℤ_[p]) :
    z ∈ I.topologicalClosure := by
  obtain ⟨y, hy, e⟩ := full (red_mem_rp hc.iso.source hz.1)

  let f := GeneralLinearGroup.map (n := Fin c.m) (Zp_Qpbar p)
  have inj : Function.Injective f :=
    Units.map_injective (Matrix.map_injective (Zp_Qpbar_injective p))
  have mem := hc.zp.map_mem_Z (Zp_Qpbar p) hz
  have cop : p.val.Coprime (c.Z (Qpbar p)).ncard := by
    rw [hc.reduce_Z.ncard_eq, p.prop.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt
      ((Set.ncard_pos hc.iso.finite).mpr ⟨1, hc.iso.one_Z⟩) hc.card
  refine recover_coprime hy e ((commute_map_iff inj).mp ?_) cop (inj ?_)
  · exact hc.charZero.central mem (c.H.map_mem _ (hi hy))
  · rw [map_pow, map_one]
    exact kernel_pow hc.charZero.toIsHom mem

variable {K : IntermediateField ℚ ℂ}
variable {ρ : GK K →* GL n ZHat} {ρ' : GK K →* GL (Fin c.m) ℤ_[p]}

theorem integral (hc : c.ModGood p)
    (lift : ∀ g, ρ' g ∈ c.H.pts ℤ_[p] ∧ c.q (ρ' g) = localRep ρ p g)
    (gen : GeneratedAt c ρ p)
    (full : rp p.val c.H ≤ ((globalInertia K p).map ρ').map (red p)) :
    closure (((globalInertia K p).map ρ') : Set _) = c.H.pts ℤ_[p] := by
  let I := (globalInertia K p).map ρ'
  have hi : (I : Set _) ⊆ c.H.pts ℤ_[p] := by
    rintro _ ⟨g, -, rfl⟩
    exact (lift g).1
  have sub := closure_minimal hi c.H.isClosed_pts
  have compact := c.H.isCompact_pts.of_isClosed_subset isClosed_closure sub
  have closed := (compact.image_of_continuousOn
    (hc.zp.continuousOn_q.mono sub)).isClosed
  have surj : c.star ℤ_[p] ⊆ c.q '' closure (I : Set _) := by
    rw [← gen]
    apply closure_minimal _ closed
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, subset_closure ⟨g, hg, rfl⟩, (lift g).2⟩
  refine Set.Subset.antisymm sub ?_
  intro x hx
  obtain ⟨y, hy, e⟩ := surj ⟨x, hx, rfl⟩
  have hz := hc.zp.inv_mul_Z ⟨sub hy, e⟩ ⟨hx, rfl⟩
  have hy' : y ∈ I.topologicalClosure := hy
  exact (I.topologicalClosure.mul_mem_cancel_left (inv_mem hy')).mp
    (recover_kernel hc hi full hz)

/-! ### Residual samples -/

theorem normalized_samples (hc : c.ModGood p)
    (lift : ∀ g, ρ' g ∈ c.H.pts ℤ_[p] ∧ c.q (ρ' g) = localRep ρ p g)
    (hd : RB G ρ p 2) :
    let S := (globalInertia K p).map ((red p).comp ρ')
    ∃ s, SamplesAd c s ∧ ∀ i z, z ∈ S → s i * z * (s i)⁻¹ ∈ S := by
  have mem (g) := red_mem_rp hc.iso.source (lift g).1
  let f := (red p).comp ρ'
  have h (g) : f g ∈ c.H.pts (kbar p) := hc.iso.source.mem.mp (mem g).1
  have eq (g) : c.q (f g) = redRep ρ p g :=
    (hc.zp.q_map (Zp_kbar p) (lift g).1).trans (congrArg (red p) (lift g).2)
  have m (g) : redRep ρ p g ∈ G.pts (kbar p) := by
    rw [← eq]
    exact hc.iso.star_subset ⟨_, h g, rfl⟩
  obtain ⟨s, hs, e⟩ := sample hc.iso _ m hd
  choose t ht using e
  refine ⟨f ∘ t, ⟨fun i => h (t i), ?_⟩, ?_⟩
  · simp_rw [Function.comp_apply, eq, ht]
    exact hs.2
  · rintro i _ ⟨g, hg, rfl⟩
    refine ⟨_, Subgroup.Normal.conj_mem inferInstance g hg (t i), ?_⟩
    simp only [map_mul, map_inv]
    rfl

/-! ### Second moment in a normalized target -/

variable {a b : ℕ}

def HasRow (c : Cover G) (b : ℕ) [NeZero b]
    (S : Subgroup (GL (Fin c.m) (kbar p))) (ν : Cochar (Fin c.m) (kbar p)) : Prop :=
  ∃ r : Fin b → Cochar (Fin c.m) (kbar p),
    (∀ j x, (r j).hom x ∈ c.H.pts (kbar p)) ∧ IsConjugate c.H ν (r 0) ∧
    (∀ j, (r j).1 = ν.1) ∧
    ∀ t, t ^ p.val ^ b = t → tameRow p.val r t ∈ S

theorem generate [NeZero b] (hc : c.ModGood p) (hp : 3 ≤ p.val)
    {l : Fin a → Cochar (Fin c.m) (kbar p)} (est : Estimates p.val c b l)
    {S : Subgroup (GL (Fin c.m) (kbar p))} (le : S ≤ rp p.val c.H)
    (hs : ∃ s, SamplesAd c s ∧ ∀ i z, z ∈ S → s i * z * (s i)⁻¹ ∈ S)
    (rows : ∀ i, HasRow c b S (l i)) :
    rp p.val c.H ≤ S := by
  obtain ⟨s, hs, normal⟩ := hs
  choose r mem conj weights target using rows
  let f : Family c a b (kbar p) := ⟨r, s⟩
  obtain ⟨T, ht⟩ := exists_twist (K := kbar p) p.val (NeZero.pos b) hp
  obtain ⟨N, d, e, P, hde, hP, hdeg, hz, hg⟩ := est f weights ⟨hs, mem, conj⟩ T

  have maps : Set.MapsTo (script f T N) (locus p.val (principal P)) S := by
    intro x hx
    refine seqProd_mem fun u => seqProd_mem fun i => seqProd_mem fun j => ?_
    refine normal j _ ?_
    obtain ⟨t, h, eq⟩ := decoded_twist ht hx.2 u (i, j)
    rw [eq]
    exact target i t h
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := quotient p.val hc.iso.source hde hP hdeg
    (fun _ hx => le (maps hx)) hz hg hx
  exact mul_mem (maps hu) (inv_mem (maps hv))

theorem row [NeZero b] (hc : c.ModGood p)
    {I S : Subgroup (GL (Fin c.m) (kbar p))} (le : I ≤ S)
    {μ ν : Cochar (Fin c.m) (kbar p)}
    (mem : ∀ t, μ.hom t ∈ c.H.pts (kbar p))
    (below : Tame.Below c.H p b I μ ν) :
    HasRow c b S μ := by
  obtain ⟨y, hy, e⟩ := below.conj
  refine ⟨fun i => (μ.conj y).fr p.val i.val, ?_, ⟨y, hy, ?_⟩, fun _ => rfl, ?_⟩
  · intro i t
    obtain ⟨x, rfl⟩ := Cochar.pow_surj p.val i.val t
    rw [Cochar.fr_hom_pow, Cochar.conj_hom]
    exact c.H.map_mem _ (hc.iso.source.mul_mem
      (hc.iso.source.mul_mem hy (mem x)) (hc.iso.source.inv_mem hy))
  · simp [Cochar.conj_hom]
  · intro t ht
    rw [tameRow_fr, Cochar.frProd]
    simp_rw [Cochar.fr_congr _ _ e]
    exact le (below.prod_inertia t ht)

/-! ### Effective bound for the local labelled criterion -/

open Effective

section
open Tame
open OAI.NumberTheory.Transcendence.Deep

structure Criterion (G : Model n) (μ : Cochar n qbar) (N L : ℕ) (p : Nat.Primes) : Prop where
  integral (ι : qbar →+* Qpbar p) : IsInt (μ.map ι).2
  mem (ι : qbar →+* Qpbar p) (t) : (μ.red p ι).hom t ∈ G.pts (kbar p)
  extract (ι : qbar →+* Qpbar p) (β : inertia p →* GL n ℤ_[p])
    (mem : ∀ g, β g ∈ G.pts ℤ_[p]) (label : ILabelled G μ N L ι β) :
    ∃ ν, Below G p (tameLevel n) ((red p).comp β).range (μ.red p ι) ν

theorem can_criterion [TestSearch] [UnramAlgorithm] :
    Can (ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n], finData n ⟶ₑ
      INPUT (G : Model n) (μ : Cochar n qbar) (N : ℕ),
      ALL (_ : G.IsGroup ℂ) (_ : ∀ t, (μ.base ℂ).hom t ∈ G.pts ℂ),
      FIND z : ℕ × ℕ, ∀ p : Nat.Primes, z.2 < p.val → Criterion G μ N z.1 p) := by
  eff_intro' n G μ N grp mem
  eff_obtain x cert := TestSearch.algorithm n G μ grp mem
  · eff
  · eff
  · eff
  eff_obtain D en := find_enough n G μ x.1
  · eff
  · eff
  · eff
  · eff
  eff_obtain bm cm := can_cleanGL n μ.2
  · eff
  · eff
  eff_obtain br cr := can_cleanFamily n x.1 x.2.1
  · eff
  · eff
  · eff
  eff_use (lengthNeeded N D, max (cost N D) (max x.2.2 (max bm br)))
  · eff
  · intro p hp
    simp only [max_lt_iff] at hp
    obtain ⟨h, hx, hm, hr⟩ := hp
    have spread (ι) := cert.spread p ι hx (cm p hm ι) (cr p hr ι)
    refine ⟨fun ι => (cm p hm ι).int, fun ι => (spread ι).mem, ?_⟩
    intro ι β mem' label
    refine below_labelled h label (grp.of_injective _ (pEmbed p ι).injective) mem' ?_
      x.2.1 cert.sep en (cm p hm ι) (cr p hr ι) (spread ι)
    intro t
    rw [← G.map_mem_iff _ (pEmbed p ι).injective, Cochar.map_hom]
    unfold Cochar.base
    rw [pEmbed_cochar]
    exact mem _

end

/-! ### Combining generation and extraction -/

attribute [local instance] tameLevel_ne

open ACF

def Result (c : Cover G) (μ' : Cochar (Fin c.m) qbar) (N L : ℕ) (p : Nat.Primes) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ρ : GK K →* GL n ZHat) (ρ' : GK K →* GL (Fin c.m) ℤ_[p]),
    GeneratedAt c ρ p → RB G ρ p 2 →
    (∀ g, ρ' g ∈ c.H.pts ℤ_[p] ∧ c.q (ρ' g) = localRep ρ p g) →
    (∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι) →
    (∀ ι : qbar →+* Qpbar p, Tame.Labelled c.H μ' N L ι
      (fun g => GeneralLinearGroup.map PadicInt.Coe.ringHom (ρ' (resK K ι g)))) →
    closure (((globalInertia K p).map ρ') : Set _) = c.H.pts ℤ_[p]

theorem at_prime [LW.Toolkit]
    {μ' : Cochar (Fin c.m) qbar} {l : Fin a → Cochar (Fin c.m) qbar} {N L : ℕ}
    (hc : c.ModGood p) (hp : 3 ≤ p.val)
    (crit : Criterion c.H μ' N L p) (hl : IsOrbit μ' l)
    {M : ℕ} (hM : 10 * M < p.val) {ι : qbar →+* Qpbar p}
    (u : Uniform c (tameLevel (Fin c.m)) l M (World.residue p ι)) :
    Result c μ' N L p := by
  intro K ρ ρ' gen rb lift hu label
  refine integral hc lift gen ?_
  rw [Subgroup.map_map]
  refine generate hc hp (estimates u hM) ?_ (normalized_samples hc lift rb) ?_
  · rintro _ ⟨g, -, rfl⟩
    exact red_mem_rp hc.iso.source (lift g).1
  · intro i
    obtain ⟨σ, he⟩ := hl.exists_conj i
    let j := ι.comp σ.toRingHom
    have e : atWorld (World.residue p ι) (l i) = μ'.red p j := by
      rw [← he]
      have int : IsInt (((μ'.map σ.toRingHom).map ι).2) := by
        rw [Cochar.map_map]
        exact crit.integral j
      have h : atWorld (World.residue p ι) (μ'.map σ.toRingHom) = (μ'.map σ.toRingHom).red p ι :=
        Prod.ext rfl (World.gl_residue int)
      rw [h, Cochar.red, Cochar.map_map]
      rfl
    rw [e]

    let r := Tame.inertiaGK (hu j)
    have lab : Tame.ILabelled c.H μ' N L j (ρ'.comp r) := by
      obtain ⟨t, Y, hY, hy, hpos, act⟩ := label j
      exact ⟨t, Y, hY, hy, hpos, fun g hg => act (Subgroup.inclusion (hu j) g) hg⟩
    obtain ⟨ν, below⟩ := crit.extract j (ρ'.comp r) (fun g => (lift (r g)).1) lab
    refine row hc ?_ (crit.mem j) below
    rintro _ ⟨g, rfl⟩
    exact ⟨r g, inertiaAt_le p j ((mem_inertiaAt p j).mpr
      ⟨Subgroup.inclusion (hu j) g, g.prop, rfl⟩), rfl⟩

variable [Logic] [Transfer] [LW.Toolkit] [Groups.TangentTheory] [MaximalCoverTheory]
  [BoundaryToolkit] [Tame.TestSearch] [UnramAlgorithm] [OrbitAlgorithm]

theorem algorithm :
    Can (ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n], finData n ⟶ₑ
      INPUT (G : Model n) (c : Cover G) (μ' : Cochar (Fin c.m) qbar) (N : ℕ),
      ALL (μ : Cochar n qbar) (_ : Generating G μ) (_ : c.IsMaximal μ) (_ : c.IsLift μ μ'),
      FIND z : ℕ × ℕ, ∀ p : Nat.Primes, z.2 < p.val → Result c μ' N z.1 p) := by
  eff_intro' n G c μ' N μ gen maximal lift
  eff_obtain a (ha) := OrbitAlgorithm.can (Fin c.m) μ'
  · eff
  · eff
  eff_obtain l hl := ha eff_snd
  eff_obtain b hb := uniform_algorithm n G c a (tameLevel (Fin c.m)) l μ μ' gen maximal lift hl
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain s hs := BoundaryToolkit.spread n G c maximal.toGood
  · eff
  · eff
  · eff
  · eff
  eff_obtain z hz := can_criterion (Fin c.m) c.H μ' N maximal.iso.source lift.mem
  · eff
  · eff
  · eff
  · eff
  eff_use (z.1, max b (max s z.2))
  · eff
  · intro p hp
    simp only [max_lt_iff] at hp
    obtain ⟨hp', M, hM, u⟩ := hb p hp.1
    let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
    exact at_prime (hs p hp.2.1) hp' (hz p hp.2.2) hl hM (u ι)

public theorem assemblyStep [EnumQbar] : GenerationLift where
  generation {n _ _ G μ c μ'} gen maximal lift N := by
    obtain ⟨rep, hr⟩ := exists_rep_finData n
    have : Eff G := Can.of_enumerate (by eff) _
    have : Eff c := Can.of_enumerate (by eff) _
    have : Eff μ' := Can.of_enumerate (by eff) _
    have h : Can (FIND z : ℕ × ℕ, ∀ p : Nat.Primes, z.2 < p.val → Result c μ' N z.1 p) := by
      eff_apply algorithm n G c μ' N μ gen maximal lift <;> eff
    obtain ⟨z, hz, _⟩ := can_eFind_iff.mp h
    have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
      rw [← Nat.cofinite_eq_atTop]
      exact Subtype.val_injective.tendsto_cofinite
    refine ⟨z.1, ?_⟩
    filter_upwards [ht.eventually (eventually_gt_atTop z.2)] with p hp
    exact fun {K} => hz p hp K

end OAI.NumberTheory.Transcendence.MumfordTate.J.GenerationLift
