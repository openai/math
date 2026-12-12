module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Local
public import OAI.NumberTheory.Transcendence.Torsion.Realize
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic

/-! # Shared language for Paper 1 §J

Coordinates in a stable lattice, action as in §E. Primes as `Nat.Primes`.
Inertia-generated subgroups are **not** topologically closed by definition;
`GeneratedAt` is about their topological closure.

* `IsRep`: adelic representation with common Zariski closure G
* `RB`: residual low-degree equations test
* `Residual`: inertia gives the right reduction
* `GeneratedAt`: inertia gives exactly G* at p
* `OpenAt`: open image at p
* `UnramifiedAt`: triviality on inertia in every other coordinate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ}
variable (G : Model n) (ρ : GK K →* GL n ZHat) (p : Nat.Primes)

/-- Integral projection. -/
def proj : GL n ZHat →* GL n ℤ_[p] :=
  GeneralLinearGroup.map (ZHat.proj p)

/-- Local image, integral. -/
def localRep : GK K →* GL n ℤ_[p] := (proj p).comp ρ

def red : GL n ℤ_[p] →* GL n (kbar p) :=
  GeneralLinearGroup.map (Zp_kbar p)

def redRep : GK K →* GL n (kbar p) :=
  (red p).comp (localRep ρ p)

/-- Image by restriction of local inertia. -/
def inertiaAt (K : IntermediateField ℚ ℂ) {p : Nat.Primes}
    (ι : qbar →+* Qpbar p) : Subgroup (GK K) :=
  ((inertia p).map (resQ ι)).subgroupOf _

variable (K) in
def globalInertia : Subgroup (GK K) :=
  ⨆ (ι : qbar →+* Qpbar p), inertiaAt K ι

def inertiaImage : Subgroup (GL n ℤ_[p]) :=
  (globalInertia K p).map (localRep ρ p)

def S : Subgroup (GL n (kbar p)) :=
  (inertiaImage ρ p).map (red p)

structure IsRep : Prop where
  continuous : Continuous ρ
  dense (p : Nat.Primes) : zClosure (Set.range (realize ρ p)) = G.pts ℂ

def RB (d : ℕ) : Prop :=
  ∀ f : MvPolynomial (Bool × n × n) (kbar p), f.totalDegree ≤ d →
    (∀ g, MvPolynomial.eval (glEntries (redRep ρ p g)) f = 0) →
    ∀ x ∈ G.pts (kbar p), MvPolynomial.eval (glEntries x) f = 0

def rbTask : ETask :=
  INPUT d : ℕ, FIND b : ℕ, ∀ q : Nat.Primes, b < q.val → RB G ρ q d

def OpenAt : Prop :=
  IsOpen ((↑) ⁻¹' Set.range (localRep ρ p) : Set (G.pts ℤ_[p]))

def UnramifiedAt : Prop :=
  ∀ q : Nat.Primes, q ≠ p → globalInertia K p ≤ (localRep ρ q).ker


variable {G}

structure Residual (c : Cover G) (ρ : GK K →* GL n ZHat) (p : Nat.Primes) : Prop where
  star (x) : x ∈ c.star ℤ_[p] ↔ x ∈ G.pts ℤ_[p] ∧ red p x ∈ S ρ p
  coprime : S ρ p ≤ Subgroup.closure {x | x ∈ S ρ p ∧ (orderOf x).Coprime p.val}

def GeneratedAt (c : Cover G) (ρ : GK K →* GL n ZHat) (p : Nat.Primes) : Prop :=
  closure (inertiaImage ρ p : Set (GL n ℤ_[p])) = c.star ℤ_[p]

/-! ## Inertia -/

lemma inertiaAt_le (ι : qbar →+* Qpbar p) : inertiaAt K ι ≤ globalInertia K p :=
  le_iSup (fun ι => inertiaAt K ι) ι

lemma mem_inertiaAt (ι : qbar →+* Qpbar p) {σ : GK K} :
    σ ∈ inertiaAt K ι ↔ ∃ g : localGal K ι, (g : GQp p) ∈ inertia p ∧ resK K ι g = σ := by
  constructor
  · rintro ⟨g,hg,h⟩
    have h' : g ∈ localGal K ι := (mem_localGal ..).mpr (h.symm ▸ σ.prop)
    exact ⟨⟨g,h'⟩,hg,Subtype.ext h⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g,hg,rfl⟩

instance : (globalInertia K p).Normal where
  conj_mem x hx g := by
    let f := (MulAut.conj g).toMonoidHom
    suffices globalInertia K p ≤ (globalInertia K p).comap f by
      exact this hx
    apply iSup_le
    rintro ι y ⟨z,hz,hy⟩
    apply inertiaAt_le p (ι.comp (g.val⁻¹).toRingEquiv.toRingHom)
    exact ⟨z,hz, by rw [resQ_pre, inv_inv, hy]; rfl⟩

lemma inertiaImage_le_range : inertiaImage ρ p ≤ (localRep ρ p).range :=
  Subgroup.map_le_range _ _

lemma map_globalInertia_redRep :
    (globalInertia K p).map (redRep ρ p) = S ρ p :=
  (Subgroup.map_map _ _ _).symm

lemma S_le_range : S ρ p ≤ (redRep ρ p).range := by
  rw [← map_globalInertia_redRep]
  exact Subgroup.map_le_range _ _

lemma conj_mem_inertiaImage (g : GK K) {x} (hx : x ∈ inertiaImage ρ p) :
    localRep ρ p g * x * (localRep ρ p g)⁻¹ ∈ inertiaImage ρ p := by
  rcases hx with ⟨x,hx,rfl⟩
  exact ⟨_, Subgroup.Normal.conj_mem inferInstance x hx g, by rw [map_mul, map_mul, map_inv]⟩

lemma conj_mem_S (g : GK K) {x} (hx : x ∈ S ρ p) :
    redRep ρ p g * x * (redRep ρ p g)⁻¹ ∈ S ρ p := by
  rw [← map_globalInertia_redRep] at hx ⊢
  rcases hx with ⟨x,hx,rfl⟩
  exact ⟨_, Subgroup.Normal.conj_mem inferInstance x hx g, by rw [map_mul, map_mul, map_inv]⟩

/-! ## Topological facts -/

attribute [local instance] matrix_compactSpace

variable {R R' : Type} [CommRing R] [TopologicalSpace R]
    [CommRing R'] [TopologicalSpace R']

lemma continuous_GL_iff {X : Type*} [TopologicalSpace X] (f : X → GL n R) :
    Continuous f ↔ ∀ i, Continuous (fun x => glEntries (f x) i) := by
  rw [Units.continuous_iff]
  constructor
  · rintro ⟨h,h'⟩ ⟨(_|_),i,j⟩
    · exact h.matrix_elem i j
    · exact h'.matrix_elem i j
  · exact fun h ↦ ⟨continuous_matrix (fun i j => h (false,i,j)),
      continuous_matrix (fun i j => h (true,i,j))⟩

lemma continuous_glEntries :
    Continuous (glEntries (n := n) (R := R)) :=
  continuous_pi ((continuous_GL_iff id).mp continuous_id)

lemma continuous_GLmap (f : R →+* R') (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map (n := n) f) := by
  refine (continuous_GL_iff _).mpr (fun i ↦ ?_)
  simp only [glEntries_map, Function.comp_apply]
  exact hf.comp ((continuous_GL_iff id).mp continuous_id i)

lemma continuous_proj : Continuous (proj (n := n) p) :=
  continuous_GLmap _ (ZHat.continuous_proj p)

lemma Cover.IsHom.continuousOn_q {c : Cover G} (h : c.IsHom R) :
    ContinuousOn c.q (c.H.pts R) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_GL_iff]
  rintro ⟨(_|_),i,j⟩
  · exact ((continuous_GL_iff _).mp continuous_subtype_val (false,c.loc i,c.loc j)).congr
      (fun x => by
        change _ = (c.q x.val).val i j
        rw [(h.mapsTo x.prop).val]
        rfl)
  · exact ((continuous_GL_iff _).mp continuous_subtype_val (true,c.loc i,c.loc j)).congr
      (fun x => by
        change _ = ((c.q x.val)⁻¹).val i j
        rw [(h.mapsTo x.prop).inv]
        rfl)

variable (G)

lemma Model.isClosed_pts [IsTopologicalRing R] [T2Space R] : IsClosed (G.pts R) := by
  simp only [Model.pts, Set.ofPred_forall]
  refine isClosed_iInter (fun f ↦ isClosed_iInter (fun _ ↦ isClosed_eq ?_ continuous_const))
  exact (((MvPolynomial.map (algebraMap ℤ R) f).continuous_eval).comp
    continuous_glEntries).congr (fun x ↦ by
      rw [Function.comp_apply, MvPolynomial.eval_map, MvPolynomial.aeval_def])

lemma Model.isCompact_pts [IsTopologicalRing R] [T2Space R] [CompactSpace R] :
    IsCompact (G.pts R) :=
  G.isClosed_pts.isCompact

variable {G ρ}

lemma Cover.IsHom.isCompact_star [IsTopologicalRing R] [T2Space R] [CompactSpace R]
    {c : Cover G} (h : c.IsHom R) : IsCompact (c.star R) :=
  c.H.isCompact_pts.image_of_continuousOn h.continuousOn_q

lemma IsRep.continuous_localRep (h : IsRep G ρ) :
    Continuous (localRep ρ p) :=
  (continuous_proj p).comp h.continuous

/-! ## Membership -/

variable (ρ) in
lemma stdEmb_localRep (g : GK K) :
    GeneralLinearGroup.map (stdEmbInt p) (localRep ρ p g) = realize ρ p g := rfl

namespace IsRep
variable (h : IsRep G ρ)
include h

lemma realize_mem (g : GK K) : realize ρ p g ∈ G.pts ℂ :=
  h.dense p ▸ subset_zClosure (Set.mem_range_self _)

lemma localRep_mem (g : GK K) : localRep ρ p g ∈ G.pts ℤ_[p] :=
  (G.map_mem_iff _ (stdEmbInt_injective p)).mp (h.realize_mem p g)

lemma redRep_mem (g : GK K) : redRep ρ p g ∈ G.pts (kbar p) :=
  G.map_mem (Zp_kbar p) (h.localRep_mem p g)

lemma inertiaImage_subset : (inertiaImage ρ p : Set (GL n ℤ_[p])) ⊆ G.pts ℤ_[p] := by
  rintro _ ⟨g,-,rfl⟩
  exact h.localRep_mem p g

lemma S_subset : (S ρ p : Set (GL n (kbar p))) ⊆ G.pts (kbar p) := by
  rw [← map_globalInertia_redRep]
  rintro _ ⟨g,-,rfl⟩
  exact h.redRep_mem p g

end IsRep

end OAI.NumberTheory.Transcendence.MumfordTate.J
