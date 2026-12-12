module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueAdelic
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageComparison
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageFormula
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverBasic

/-! # Adelic evaluation

* Membership in the finite adelic points may be detected pointwise.
* If two covers adelically match a single image then we get local
  lifting conditions on integral points at almost all primes.
* Reconciliation of the effective group's points (via explicit
  equations) with intrinsic points; matching and openness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Function

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)}
    {n' : Type} [DecidableEq n'] [Fintype n']
    {G' : Subgroup (GL n' ℂ)}
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m']
    {H' : Subgroup (GL m' ℂ)}

open Arith.Local Filter Topology
open scoped Adeles

def afFiber (p : Nat.Primes) : AF →ₐ[ℚ] ℂ :=
  ({stdEmb p with commutes' := fun x => by simp} : ℚ_[p] →ₐ[ℚ] ℂ).comp (afEval p)

lemma afFiber_joint : JointTest (fun p => (afFiber p).toRingHom) :=
  fun _ _ h => joint_af (fun p => (stdEmb p).injective (h p))

def afFiberGL (p : Nat.Primes) : GL n AF →* GL n ℂ :=
  GeneralLinearGroup.map (afFiber p).toRingHom

lemma afFiberGL_toAf (p : Nat.Primes) (x : IntTuples n) :
    afFiberGL p (toAf x) = GeneralLinearGroup.map (stdEmbInt p) (x p) :=
  congrArg (GeneralLinearGroup.map (stdEmb p)) (eval_toAf p x)

lemma afFiberGL_rat (p : Nat.Primes) (x : GL n AF) :
    afFiberGL p x ∈ (GeneralLinearGroup.map (stdEmb p)).range :=
  ⟨GeneralLinearGroup.map (afEval p).toRingHom x, rfl⟩

lemma QConnected.mem (h : QConnected G) {x : GL n AF} :
    x ∈ modelPoints ℚ (SetLike.coe G) AF ↔ ∀ p, afFiberGL p x ∈ G := by
  constructor
  · intro hx p
    change _ ∈ SetLike.coe G
    exact (h.closed.modelPoints_complex h.defined) ▸ modelPoints.map_mem (afFiber p) hx
  · intro hx
    exact modelPoints.mem_of_forall (g := afFiber) (fun h => afFiber_joint h)
      (fun p => subset_modelPoints _ (hx p))

variable {Γ : Subgroup (GL n AF)} {p : H →* G} {p' : H' →* G}

def LocalDomination (p : H →* G) (p' : H' →* G) (ℓ : Nat.Primes) : Prop :=
  ∀ x : H, x.val ∈ (GeneralLinearGroup.map (stdEmbInt ℓ)).range →
    ∃ y : H', y.val ∈ (GeneralLinearGroup.map (stdEmb ℓ)).range ∧ p' y = p x

lemma AdelicMatches.locally
    {hp : RationalCover p} {hp' : RationalCover p'}
    (h : AdelicMatches Γ hp) (h' : AdelicMatches Γ hp') :
    ∀ᶠ ℓ in cofinite, LocalDomination p p' ℓ := by
  have ev := h.eventually_lift h'
  rw [nhds_subtype] at ev
  obtain ⟨U,hu,hs⟩ := ev
  have hu' : toAf ⁻¹' U ∈ 𝓝 1 := openEmbedding_toAf.continuous.tendsto 1 (by rw [map_one]; exact hu)
  rw [nhds_pi] at hu'
  obtain ⟨I,hi,t,ht,hle⟩ := mem_pi.mp hu'
  filter_upwards [hi.compl_mem_cofinite] with ℓ hℓ
  rintro x ⟨z,hz⟩
  let a : IntTuples m := Pi.mulSingle ℓ z
  have ha : afFiberGL ℓ (toAf a) = x.val := by simpa [a, afFiberGL_toAf]
  have hU : toAf a ∈ U := by
    apply hle
    intro q hq
    have : q ≠ ℓ := by rintro rfl; exact hℓ hq
    simpa [a, this] using mem_of_mem_nhds (ht q)
  let b : hp.defined.modelSubgroup AF := ⟨toAf a, hp.surjection.source.mem.mpr <| by
    intro q
    rcases eq_or_ne q ℓ with rfl|hne
    · exact ha.symm ▸ x.prop
    · simp [afFiberGL_toAf, a, hne]⟩
  obtain ⟨c,hc⟩ := @hs b hU
  refine ⟨⟨_, hp'.surjection.source.mem.mp c.prop ℓ⟩, afFiberGL_rat _ _, Subtype.ext ?_⟩
  calc
    _ = afFiberGL ℓ (hp'.adelicMap c) := (hp'.surjection.map_push (afFiber _) rfl).symm
    _ = afFiberGL ℓ (hp.adelicMap b) := congrArg _ hc
    _ = _ := hp.surjection.map_push (afFiber _) ha

lemma AdelicMatches.open_iff [AdelicUniqueness]
    {hp : RationalCover p} (h : AdelicMatches Γ hp)
    (hc : IsCompact (SetLike.coe Γ))
    (hle : SetLike.coe Γ ⊆ modelPoints ℚ (SetLike.coe G) AF) :
    IsOpen {x : modelPoints ℚ G AF | x.val ∈ Γ} ↔ Injective (G.subtype.comp p) := by
  rw [← matches_identity_iff hp.surjection.target hc hle]
  constructor
  · intro ho
    obtain ⟨e,he⟩ := AdelicUniqueness.iso h ho
    have : p = e.toMonoidHom := MonoidHom.ext (fun x => (he.over x).symm)
    rw [this]
    exact Subtype.val_injective.comp e.injective
  · intro hi
    let i := RationalCover.identity hp.surjection.target
    obtain ⟨f,hf,ef⟩ := hp.surjection.factor (QSurjection.identity hp.surjection.source)
      (fun x hx => hi (congrArg Subtype.val ((MonoidHom.mem_ker.mp hx).trans (map_one p).symm)))
    obtain ⟨e,he⟩ := (hp.iso i ⟨p,hp.surjection,fun _ => rfl⟩ ⟨f,hf, fun y => by
      obtain ⟨x,rfl⟩ := hp.surjective y
      rw [ef]
      rfl⟩).exists
    exact h.transfer i he

variable {A : Model n} {c : Cover A}

lemma Model.Good.qConnected (h : A.Good) : QConnected (A.group ℂ) :=
  ⟨h.isGroup.closed, h.isGroup.definedOver, by rw [h.isGroup.coe]; exact h.connected⟩

lemma Model.Good.pts_af (h : A.Good) :
    A.pts AF = modelPoints ℚ (SetLike.coe (A.group ℂ)) AF := by
  refine Set.ext (fun x => afFiber_joint.mem.trans ?_)
  exact (forall_congr' (fun _ => h.isGroup.mem.symm)).trans h.qConnected.mem.symm

lemma Cover.Good.rationalCover (h : c.Good) :
    RationalCover h.iso.toIsHom.hom :=
  (show QSurjection h.iso.toIsHom.hom from
    ⟨h.upstairs.qConnected, h.iso.regular,
      fun σ _ _ hx _ => (h.iso.q_map σ.toRingHom (h.upstairs.isGroup.mem.mp hx)).symm,
      h.iso.surjective_hom⟩).cover h.iso.finite_ker

lemma Cover.Good.adelicMap_eq (h : c.Good) (x) :
    h.rationalCover.adelicMap x = c.q x.val := by
  have hx : x.val ∈ c.H.pts AF := by rw [h.upstairs.pts_af]; exact x.prop
  apply afFiber_joint.gl
  intro p
  rw [← h.af.q_map _ hx]
  exact h.rationalCover.surjection.map_push (afFiber p)
    (y := ⟨_, c.H.pts_subset (c.H.map_mem _ hx)⟩) rfl

namespace AdelicComparison

variable {K : IntermediateField ℚ ℂ} {ρ : GK K →* GL n ZHat}

lemma le_model (a : AdelicComparison ρ c) (h : c.Good) :
    SetLike.coe (adelicRep ρ).range ⊆ modelPoints ℚ (SetLike.coe (A.group ℂ)) AF := by
  rw [← h.downstairs.pts_af]
  rintro _ ⟨σ,rfl⟩
  exact a.mem σ

lemma match_cover (a : AdelicComparison ρ c) (h : c.Good) :
    AdelicMatches (adelicRep ρ).range h.rationalCover := by
  have eq : SetLike.coe (c.H.group AF) =
      SetLike.coe (h.rationalCover.defined.modelSubgroup AF) :=
    h.upstairs.af.coe.trans h.upstairs.pts_af
  let i := Subgroup.inclusion (SetLike.coe_injective eq).le
  obtain ⟨U,ho,hk,hc⟩ := a.commensurable
  refine ⟨U.map i, (Homeomorph.setCongr eq).isOpenMap _ ho,
    hk.image (Homeomorph.setCongr eq).continuous, ?_⟩
  rwa [Subgroup.map_map, show h.rationalCover.adelicMap.comp i =
    (A.group AF).subtype.comp a.hom.hom from MonoidHom.ext (fun x => h.adelicMap_eq (i x))]

theorem open_iff [AdelicUniqueness]
    (a : AdelicComparison ρ c) (h : c.Good) :
    AdelicOpen A ρ ↔ Injective ((A.group ℂ).subtype.comp h.iso.toIsHom.hom) := by
  rw [AdelicOpen, h.downstairs.pts_af]
  exact (a.match_cover h).open_iff (isCompact_range a.continuous) (a.le_model h)

end AdelicComparison

open Effective

/-- This concludes the rows step of conceptual + effective image description. -/
theorem RowsAlgorithm.assemblyStep [AdelicUniqueness] [EnumQbar] : RowsAlgorithm where
  can := by
    eff_intro n _ _ _ _ G c d b P K _ ρ h v _
    eff_obtain z hz := can_formula K n ρ G c d b P h v
    iterate 6 eff
    eff_use z
    · eff
    exact ⟨hz, hz.comparison, hz.comparison.open_iff h.good⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J
