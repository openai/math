module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.GlobalSpec
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Hermite
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Groups.Separation.Trace
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Generic Frobenius trace profiles (Paper 1, §J.7)

We extract a boundary cocycle from a generic compatible Frobenius
class. The key invariant on a lift `y` of a matrix `x` is the function
`z ↦ trace (y * z)` on the finite central kernel. Changing the lift
translates that function. Its translation orbit only depends on the
conjugacy class of the semisimple part of `x`: pass to the
semisimple part upstairs, then lift a conjugation.

Generically such a profile is injective. Given a Galois orbit
compatibility hypothesis on Frobenius classes downstairs, take
a generic Frobenius and an algebraic lift of an element of its
semisimple class. Galois acts on its profile by translation and
the natural action on the kernel; the translation part gives a
continuous cocycle. Each local realization of that semisimple class
has a lift with that same profile; hence that local boundary class
is represented by the restriction of the cocycle.

Then we explain the passage to arbitrary elements, following the
paper: finiteness by Hermite, and removal of a last exceptional
prime by a cyclic-agreement argument. The output `Global.exists_match`
feeds the effective algorithm, which will use Hermite a second time.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Effective Arith.Local Filter
open scoped Classical

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n}
variable {K : IntermediateField ℚ ℂ}

variable {c : Cover G} {ρ : GK K →* GL n ZHat}

namespace Cover.IsHom

variable {R : Type} [CommRing R]

lemma mul_mem_Z (h : c.IsHom R) {y z} (hy : y ∈ c.Z R) (hz : z ∈ c.Z R) :
    y*z ∈ c.Z R :=
  h.mul_Z_fiber hy hz

lemma inv_mem_Z (h : c.IsHom R) {y} (hy : y ∈ c.Z R) : y⁻¹ ∈ c.Z R := by
  simpa using h.inv_mul_Z hy h.one_Z

end Cover.IsHom

namespace Global

local notation "GLm" => GeneralLinearGroup.map

/-! ## Zariski openness in the Galois group -/

open Set

lemma closed_pullback {k : Type} [Field k] [TopologicalSpace k]
    [IsTopologicalRing k] [T2Space k]
    (f : k →+* ℂ) {s : Set (GL n ℂ)} (hs : ZClosed s) :
    IsClosed ((GLm f) ⁻¹' s) := by
  let := f.toAlgebra
  let T := (GLm f) ⁻¹' s
  let S := GLm f '' T
  have h : DefinedOver k S := by
    rintro σ hσ _ ⟨x, hx, rfl⟩
    rw [twist_gl_eq_map]
    exact ⟨x, hx, Units.ext (Matrix.ext (fun _ _ ↦ (hσ _).symm))⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx
  change GLm f x ∈ s
  apply zClosure_minimal (image_preimage_subset (GLm f) s) hs
  rw [← h.zClosureOver_eq, mem_zClosureOver_iff_GLRelations]
  intro q hq
  let i := Algebra.ofId k ℂ
  have he (y : GL n k) :
      MvPolynomial.aeval (glEntries (GLm f y)) q =
        i (MvPolynomial.eval (glEntries y) q) := by
    rw [← MvPolynomial.aeval_eq_eval]
    exact aeval_glEntries_map i y q
  rw [he, map_eq_zero_iff i i.injective]
  refine closure_minimal (t := {y | MvPolynomial.eval (glEntries y) q = 0}) ?_
    (isClosed_eq (q.continuous_eval.comp continuous_glEntries) continuous_const) hx
  intro y hy
  change _ = 0
  rw [← map_eq_zero_iff i i.injective, ← he]
  exact ((mem_zClosureOver_iff_GLRelations.mp
    (subset_zClosureOver (show GLm f y ∈ S from ⟨y, hy, rfl⟩))) q hq)

lemma open_realize (hρ : IsRep G ρ) (p : Nat.Primes)
    {s} (hs : ZOpen (s : Set (GL n ℂ))) :
    IsOpen (realize ρ p ⁻¹' s) := by
  rw [← isClosed_compl_iff]
  exact (closed_pullback (stdEmb p) hs.compl).preimage
    ((continuous_GLmap (algebraMap ℤ_[p] ℚ_[p]) (continuous_algebraMap _ _)).comp
      (hρ.continuous_localRep p))

private lemma irreducible_model (h : G.Good) : ZIrreducible (G.pts ℂ) := by
  rw [← h.isGroup.coe]
  exact ZConnected.zIrreducible_subgroup (by rw [h.isGroup.coe]; exact h.connected)

lemma open_inter_realize (hρ : IsRep G ρ) (hG : G.Good)
    (p : Nat.Primes) {s} (hs : ZOpen (s : Set (GL n ℂ)))
    (hne : (G.pts ℂ ∩ s).Nonempty)
    {U : Set (GK K)} (hU : IsOpen U) (hneU : U.Nonempty) :
    (U ∩ realize ρ p ⁻¹' s).Nonempty := by
  obtain ⟨a, ha⟩ := hneU
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun g : GK K ↦ (g * ·) ⁻¹' U) (fun _ ↦ hU.preimage (continuous_const.mul continuous_id))
    (fun g _ ↦ mem_iUnion.mpr ⟨a*g⁻¹, by simpa [mul_assoc]⟩)
  let T (g : t) := (realize ρ p g.val * ·) ⁻¹' sᶜ
  have hc (g) : ZClosed (T g) := hs.compl.preimage (regular_const.mul regular_id)
  by_contra hn
  have h : G.pts ℂ ⊆ ⋃ g, T g := by
    rw [← hρ.dense p]
    apply zClosure_minimal _ (zClosed_iUnion hc)
    rintro _ ⟨σ, rfl⟩
    obtain ⟨g, hg, hg'⟩ := mem_iUnion₂.mp (ht (mem_univ σ))
    exact mem_iUnion.mpr ⟨⟨g, hg⟩, fun hmem ↦ hn ⟨g*σ, hg',
      mem_preimage.mpr (by rw [map_mul]; exact hmem)⟩⟩

  obtain ⟨g, hg⟩ := (irreducible_model hG).subset_iUnion hc h
  obtain ⟨x, hx, hx'⟩ := hne
  exact hg (hG.isGroup.mul_mem (hG.isGroup.inv_mem (hρ.realize_mem p g.val)) hx)
    (by simpa)

/-! ## Generic trace separation on the central kernel -/

private lemma eq_one_of_torsion_trace (A : Matrix n n ℂ) (h : IsOfFinOrder A)
    (ht : ∀ i : ℕ, (A^i).trace = (1 : Matrix n n ℂ).trace) :
    A = 1 := by
  obtain ⟨d, hd, hA⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  let B := (d:ℂ)⁻¹ • ∑ i ∈ Finset.range d, A^i
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hb : A * B = B := by
    suffices (A - 1) * B = 0 by simpa [sub_mul, sub_eq_zero]
    unfold B
    rw [mul_smul_comm, mul_geom_sum, hA, sub_self, smul_zero]
  have hb' (i : ℕ) : A^i * B = B := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, hb, ih]
  have hi : IsIdempotentElem B := by
    change ((d:ℂ)⁻¹ • _) * B = B
    rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [hb', Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hd', one_smul]
  have he : 1 - B = 0 := by
    apply toLinAlgEquiv'.injective
    rw [map_zero]
    apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (hi.one_sub.map _)
    apply (Matrix.trace_toLin'_eq _).trans
    unfold B
    rw [trace_sub, trace_smul, trace_sum]
    simp_rw [ht, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hd', one_smul, sub_self]
  rw [← sub_eq_zero.mp he, mul_one] at hb
  exact hb

private def profile {R : Type} [CommRing R] (y z : GL n R) : R :=
  (y*z).val.trace

private lemma eq_of_profile (h : c.Isogeny ℂ) {z z'}
    (hz : z ∈ c.Z ℂ) (hz' : z' ∈ c.Z ℂ)
    (he : ∀ y ∈ c.H.pts ℂ, profile y z = profile y z') :
    z = z' := by
  let w := z⁻¹*z'
  have hw (i : ℕ) : w^i ∈ c.Z ℂ := by
    induction i with
    | zero => simpa using h.one_Z
    | succ i ih => simpa [pow_succ] using h.mul_mem_Z ih (h.inv_mul_Z hz hz')
  have ho : IsOfFinOrder w := by
    rw [← finite_powers]
    exact h.finite.subset (by rintro _ ⟨i, rfl⟩; exact hw i)
  apply inv_mul_eq_one.mp (Units.ext _)
  refine eq_one_of_torsion_trace w.val ((Units.coeHom _).isOfFinOrder ho) (fun i ↦ ?_)
  simp only [← Units.val_pow_eq_pow_val]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← ih]
    simpa only [profile, mul_assoc, inv_mul_cancel, mul_one] using
      (he _ (h.mul_mem_Z (hw i) (h.inv_mem_Z hz)).1).symm

private lemma open_sep (c : Cover G) (hg : c.Good) :
    ∃ s : Set (GL n ℂ), ZOpen s ∧ (G.pts ℂ ∩ s).Nonempty ∧
      ∀ x ∈ G.pts ℂ ∩ s, ∃ y ∈ c.fiber x, InjOn (profile y) (c.Z ℂ) := by
  let H := c.H.group ℂ
  have h := hg.iso
  have : Affine H := h.source.closed.affine
  have : Finite (c.Z ℂ) := h.finite
  let D := (c.Z ℂ × c.Z ℂ)
  let P (d : {x : D // x.1 ≠ x.2}) : Set H :=
    {y | profile y.val d.val.1.val = profile y.val d.val.2.val}
  have hc (d) : ZClosed (P d) := by
    unfold P profile
    exact Regular.zClosed_eq (by fun_prop) (by fun_prop)
  let S := (⋃ d, P d)ᶜ
  have hs : ZOpen S := (zClosed_iUnion hc).compl
  have hir : ZIrreducible (univ : Set H) :=
    zIrreducible_univ_subtype_iff.mpr (h.source.coe.symm ▸ irreducible_model hg.upstairs)
  have hn : (univ ∩ S).Nonempty := by
    by_contra hn
    obtain ⟨d, hd⟩ := hir.subset_iUnion hc (fun y hy ↦ by
      by_contra he
      exact hn ⟨y, hy, he⟩)
    exact d.prop (Subtype.ext (eq_of_profile h d.val.1.prop d.val.2.prop (fun y hy ↦
      hd (mem_univ (⟨y, h.source.mem.mpr hy⟩ : H)))))
  have hcl : zClosure S = univ := by simpa using hir.zClosure_inter hs hn
  let f (y : H) := c.q y.val
  have hsub : f '' S ⊆ G.pts ℂ := image_subset_iff.mpr (fun y _ ↦
    h.q_mem (h.source.mem.mp y.prop))
  have hdense : G.pts ℂ ⊆ zClosure (f '' S) := by
    apply subset_trans _ h.regular_q.image_zClosure_subset
    rw [hcl]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := h.surj hx
    exact ⟨⟨y, h.source.mem.mpr hy⟩, mem_univ _, rfl⟩
  obtain ⟨s, ho, hs', hd⟩ :=
    (hs.zConstructible.image h.regular_q).exists_relative_dense_open hsub hdense
  refine ⟨s, ho, zClosure_nonempty.mp ⟨_, hd h.target.one_mem⟩, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hs' hx
  refine ⟨y.val, ⟨h.source.mem.mp y.prop, rfl⟩, ?_⟩
  intro z hz z' hz' he
  by_contra hne
  let d : D := (⟨z, hz⟩, ⟨z', hz'⟩)
  exact hy (mem_iUnion.mpr ⟨⟨d, fun e ↦ hne (congrArg Subtype.val e)⟩, he⟩)

/-! ## Comparing profiles by conjugacy -/

variable {s : Set (GL n ℂ)}

private lemma compare (h : c.Isogeny ℂ) (hs : RSys.RationalOrbit (G.group ℂ) s)
    {x x'} (hx : x ∈ s) (hx' : x' ∈ s)
    {y y'} (hy : y ∈ c.fiber x) (hy' : y' ∈ c.fiber x') :
    ∃ z ∈ c.Z ℂ, ∀ w ∈ c.Z ℂ, profile y w = profile y' (z*w) := by
  obtain ⟨g, hg, -, rfl⟩ := hs.conjugate ℂ hx hx' (isRationalPoint_complex _) (isRationalPoint_complex _)
  obtain ⟨k, hk, he⟩ := h.surj (h.target.mem.mp hg)
  have hk' : k ∈ c.fiber g := ⟨hk, he⟩
  refine ⟨_, h.inv_mul_Z hy' (h.mul_fiber (h.mul_fiber hk' hy) (h.inv_fiber hk')),
    fun w hw ↦ ?_⟩
  unfold profile
  rw [← mul_assoc y', mul_inv_cancel_left]
  exact (Separation.trace_mul_conj _ _ _ (congrArg Units.val (h.central hw hk).symm.eq)).symm

private lemma compare_ss [StructureTheory]
    (h : c.Isogeny ℂ) (hs : RSys.RationalOrbit (G.group ℂ) s)
    {x x'} (hx : ssPart x ∈ s) (hx' : x' ∈ s)
    {y y'} (hy : y ∈ c.fiber x) (hy' : y' ∈ c.fiber x') :
    ∃ z ∈ c.Z ℂ, ∀ w ∈ c.Z ℂ, profile y w = profile y' (z*w) := by
  have T := h.source.closed.theory
  have hy0 := h.source.mem.mpr hy.1
  have hys : ssPart y ∈ c.fiber (ssPart x) := by
    refine ⟨h.source.mem.mp (T.ssPart_mem hy0), ?_⟩
    rw [← hy.2]
    exact T.map_ssPart ((G.group ℂ).subtype.comp h.hom) h.regular_q ⟨y, hy0⟩
  obtain ⟨z, hz, he⟩ := compare h hs hx hx' hys hy'
  refine ⟨z, hz, fun w hw ↦ ?_⟩
  rw [← he w hw]
  exact (Separation.trace_mul_of_ssPart y _
    (congrArg Units.val (h.central hw hy.1).symm.eq)
    (congrArg Units.val (h.central hw hys.1).symm.eq)).symm

private lemma profile_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (y z : GL n R) :
    profile (GLm f y) (GLm f z) = f (profile y z) := by
  rw [profile, profile, ← map_mul, trace, trace, map_sum]
  rfl

private structure Base (c : Cover G) (s : Set (GL n ℂ)) (y : GL (Fin c.m) qbar) : Prop where
  pt : y ∈ c.H.pts qbar
  over (f : qbar →+* ℂ) : GLm f (c.q y) ∈ s
  sep : InjOn (profile y) (c.Z qbar)

private lemma exists_base [StructureTheory] (hg : c.GenericGood) (hs : RSys.RationalOrbit (G.group ℂ) s)
    (hsub : s ⊆ G.pts ℂ)
    {x} (hx : ssPart x ∈ s) {y} (hy : y ∈ c.fiber x)
    (hi : InjOn (profile y) (c.Z ℂ)) :
    ∃ k, Base c s k := by
  let h := hg.isogeny qbar
  let h' := hg.good.iso
  let i := algebraMap qbar ℂ
  obtain ⟨_, hx', hr⟩ := hs.algebraic
  obtain ⟨x', rfl⟩ := isRationalPoint_gl_iff_range.mp hr
  obtain ⟨k, hk, rfl⟩ := h.surj ((G.map_mem_iff i i.injective).mp (hsub hx'))
  refine ⟨k, hk, ?_, ?_⟩
  · intro f
    have hj : GLm i (c.q k) ∈ RSys.relationLocus ℚ s := by rw [hs.equations]; exact hx'
    rw [← hs.equations]
    intro p hp
    have hm (j : qbar →+* ℂ) :
        MvPolynomial.aeval (glEntries (GLm j (c.q k))) p = 0 ↔
        MvPolynomial.aeval (glEntries (c.q k)) p = 0 := by
      let t : qbar →ₐ[ℚ] ℂ := { j with commutes' := by intro x; simp }
      change MvPolynomial.aeval (glEntries (GLm t.toRingHom _)) _ = _ ↔ _
      rw [aeval_glEntries_map, map_eq_zero_iff t t.injective]
    exact (hm f).mpr ((hm i).mp (hj p hp))
  · obtain ⟨u, hu, he⟩ := compare_ss h' hs hx hx' hy (h.map_fiber i ⟨hk, rfl⟩)
    intro z hz z' hz' hzEq
    apply GLmap_injective i i.injective
    apply mul_left_cancel (a := u⁻¹)
    have hw := h'.mul_mem_Z (h'.inv_mem_Z hu) (h.map_mem_Z i hz)
    have hw' := h'.mul_mem_Z (h'.inv_mem_Z hu) (h.map_mem_Z i hz')
    apply hi hw hw'
    rw [he _ hw, he _ hw', mul_inv_cancel_left, mul_inv_cancel_left,
      profile_map, profile_map, hzEq]

/-! ## Profile cocycle -/

/-- The cocycle properties needed over the rationals. -/
structure Cocycle (c : Cover G) (a : GQ → GL (Fin c.m) qbar) : Prop where
  mem (g) : a g ∈ c.Z qbar
  mul (g h) : a (g*h) = a g * GLm g.toRingHom (a h)
  loc (g) : ∀ᶠ h in nhds g, a h = a g

/-- Matching a local boundary. -/
def Matches (c : Cover G) (a : GQ → GL (Fin c.m) qbar)
    (p : Nat.Primes) (x : GL n ℤ_[p]) :=
  ∀ ι : qbar →+* Qpbar p, locCochain ι a ∈ c.boundary p x

private lemma exists_profile_cocycle (hg : c.GenericGood)
    (hs : RSys.RationalOrbit (G.group ℂ) s)
    {y} (hy : Base c s y) :
    ∃ a, Cocycle c a ∧ ∀ g, profile y (a g) = g (profile y 1) := by
  let h := hg.isogeny qbar
  let i := algebraMap qbar ℂ
  have step (g : GQ) : ∃ u ∈ c.Z qbar, ∀ z ∈ c.Z qbar,
      profile y (u * GLm g.toRingHom z) = g (profile y z) := by
    let j := i.comp g.toRingHom
    obtain ⟨_, hu, he⟩ := compare hg.good.iso hs (hy.over j) (hy.over i)
      (h.map_fiber j ⟨hy.pt, rfl⟩) (h.map_fiber i ⟨hy.pt, rfl⟩)
    obtain ⟨u, hu', rfl⟩ := (hg.bijOn_Z i).surjOn hu
    refine ⟨u, hu', fun z hz ↦ ?_⟩
    apply i.injective
    rw [← profile_map, map_mul]
    change profile _ (_ * GLm j z) = j _
    rw [← he _ (h.map_mem_Z j hz), profile_map]
  choose a ha he using step
  have he1 (g) : profile y (a g) = g (profile y 1) := by simpa using he g 1 h.one_Z
  refine ⟨a, ⟨ha, ?_, ?_⟩, he1⟩
  · intro g g'
    apply hy.sep (ha _) (h.mul_mem_Z (ha _) (h.map_mem_Z _ (ha _)))
    rw [he1, he g _ (ha _), he1]
    rfl
  · intro g
    filter_upwards [eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (profile y 1)) g] with g' hg'
    exact hy.sep (ha _) (ha _) ((he1 _).trans (hg'.trans (he1 _).symm))

/-- Local profile match: works for every choice of embedding of `qbar`.
Transport the local fiber to ℂ. Compare profiles and translate the local
lift by the inverse translation, which comes from `qbar`. -/
private lemma local_lift [StructureTheory] (hg : c.GenericGood)
    (hs : RSys.RationalOrbit (G.group ℂ) s) {y} (hy : Base c s y)
    (p : Nat.Primes) (ι : qbar →+* Qpbar p) {x}
    (hx : x ∈ G.pts (Qpbar p))
    (hx' : ssPart (GLm (stdEmbBar p) x) ∈ s) :
    ∃ k ∈ c.fiber x, ∀ z ∈ c.Z qbar,
      profile k (GLm ι z) = ι (profile y z) := by
  let h := hg.isogeny qbar
  let hl := hg.isogeny (Qpbar p)
  let j := stdEmbBar p
  let i := j.comp ι
  obtain ⟨k, hk, rfl⟩ := hl.surj hx
  obtain ⟨_, hu, he⟩ := compare_ss hg.good.iso hs hx' (hy.over i)
    (hl.map_fiber j ⟨hk, rfl⟩) (h.map_fiber i ⟨hy.pt, rfl⟩)
  obtain ⟨u, hu', rfl⟩ := (hg.bijOn_Z i).surjOn hu
  refine ⟨_, hl.mul_Z_fiber ⟨hk, rfl⟩ (h.map_mem_Z ι (h.inv_mem_Z hu')), fun z hz ↦ ?_⟩
  have he' := he _ (h.map_mem_Z i (h.mul_mem_Z (h.inv_mem_Z hu') hz))
  rw [← map_mul, mul_inv_cancel_left, profile_map] at he'
  apply j.injective
  rw [← profile_map]
  rw [map_mul]
  unfold profile
  rw [mul_assoc, ← map_mul, ← map_mul (GLm ι)]
  exact he'

private lemma profile_matches [StructureTheory] (hg : c.GenericGood)
    (hs : RSys.RationalOrbit (G.group ℂ) s) {y} (hy : Base c s y)
    {a} (ha : Cocycle c a) (he : ∀ g, profile y (a g) = g (profile y 1))
    (p : Nat.Primes) {x}
    (hx : x ∈ G.pts ℤ_[p])
    (hx' : ssPart (GLm (stdEmbInt p) x) ∈ s) :
    Matches c a p x := by
  intro ι
  let hl := hg.isogeny (Qpbar p)
  rw [← stdEmbBar_Zp_Qpbar, GeneralLinearGroup.map_comp, MonoidHom.comp_apply] at hx'
  obtain ⟨k, hk, hk'⟩ := local_lift hg hs hy p ι (G.map_mem _ hx) hx'
  refine ⟨k, hk, ?_⟩
  funext g
  have hkg := hl.map_fiber g.toRingHom hk
  rw [Cover.gal_Zp] at hkg
  obtain ⟨z, hz, hze⟩ := (hg.bijOn_Z ι).surjOn (hl.inv_mul_Z hk hkg)
  change _ * _ = GLm ι (a (resQ ι g))
  rw [← hze]
  apply congrArg (GLm ι)
  apply hy.sep hz (ha.mem _)
  apply ι.injective
  rw [he, resQ_apply, ← hk' _ (hg.isogeny qbar).one_Z, ← hk' z hz, hze, map_one]
  change _ = g.toRingHom (profile k 1)
  rw [← profile_map, map_one, profile, profile, mul_inv_cancel_left, mul_one]

/-- On every nonempty open set, there is a Frobenius with a single global
cocycle matching all boundaries away from its residue characteristic. We
can avoid any one given residue characteristic. -/
lemma exists_match_except [NumberField K] [StructureTheory] [FrobeniusDensity]
    (hg : c.GenericGood) (hρ : IsRep G ρ) (ha : OrbitAgreement G ρ)
    {U : Set (GK K)} (hU : IsOpen U) (hne : U.Nonempty)
    (ℓ : Nat.Primes) :
    ∃ σ ∈ U, ∃ r a, r ≠ ℓ ∧ Cocycle c a ∧
      ∀ p, p ≠ r → Matches c a p (localRep ρ p σ) := by
  obtain ⟨v, hv, hvne, hv'⟩ := open_sep c hg.good
  unfold OrbitAgreement at ha
  obtain ⟨σ, ⟨hσ, hσ'⟩, r, ⟨hr, hr'⟩, ι, -, hF⟩ :=
    (FrobeniusDensity.dense K _ (ha.and (eventually_cofinite_ne ℓ))).inter_open_nonempty
      _ (hU.inter (open_realize hρ ℓ hv))
      (open_inter_realize hρ hg.good.downstairs ℓ hv hvne hU hne)
  obtain ⟨s, hsub, hs, hss⟩ := hr ι σ hF
  obtain ⟨y, hy, hi⟩ := hv' _ ⟨hρ.realize_mem ℓ σ, hσ'⟩
  obtain ⟨k, hk⟩ := exists_base hg hs hsub (hss ℓ (Ne.symm hr')) hy hi
  obtain ⟨a, hc, he⟩ := exists_profile_cocycle hg hs hk
  exact ⟨σ, hσ, r, a, hr', hc, fun p hp ↦ profile_matches hg hs hk hc he p
    (hρ.localRep_mem p σ) (hss p hp)⟩

/-! ## Cyclic comparison

Agreement at all but finitely many primes implies cyclic agreement,
which transports local compatibility at *each* prime of good reduction.
-/

open Cover

def Cyclic (c : Cover G) (a b : GQ → GL (Fin c.m) qbar) : Prop :=
  ∀ g, ∃ z ∈ c.Z qbar, a g * alpha z g = b g

variable {a b : GQ → GL (Fin c.m) qbar} {p : Nat.Primes}

lemma cocycle_alpha {B : GL (Fin c.m) qbar} (h : c.ValidColor B) : Cocycle c (alpha B) :=
  ⟨h, alpha_cocycle B, eventually_alpha_eq B⟩

lemma res_map_GL (ι : qbar →+* Qpbar p) (g : GQp p) (z : GL n qbar) :
    GLm ι (GLm (resQ ι g).toRingHom z) = GLm g.toRingHom (GLm ι z) :=
  Units.ext (Matrix.ext (fun _ _ ↦ resQ_apply ..))

lemma loc_alpha (ι : qbar →+* Qpbar p) (z : GL n qbar) (g : GQp p) :
    GLm ι (alpha z (resQ ι g)) = delta (GLm ι z) g := by
  rw [alpha, map_mul, map_inv, res_map_GL, delta]

lemma cyclic_of_matches [FrobeniusDensity]
    (hg : c.GenericGood) (ha : Cocycle c a) (hb : Cocycle c b)
    (h : ∀ᶠ p in cofinite, c.ModGood p ∧ ∃ x, Matches c a p x ∧ Matches c b p x) :
    Cyclic c a b := by
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := .mk
  intro g
  let t : GK (⊥ : IntermediateField ℚ ℂ) := ⟨g, by rw [GK_bot]; trivial⟩
  have he : ∀ᶠ g' in nhds g, ∀ z ∈ c.Z qbar, alpha z g' = alpha z g :=
    (hg.isogeny _).finite.eventually_all.mpr (fun z _ ↦ eventually_alpha_eq z g)
  obtain ⟨σ, ⟨ha', hb', he'⟩, p, ⟨hp, x, hax, hbx⟩, ι, -, g', -, hg'⟩ :=
    mem_closure_iff_nhds.mp (FrobeniusDensity.dense _ _ h t) _
      ((continuous_subtype_val.tendsto t).eventually ((ha.loc g).and ((hb.loc g).and he)))
  obtain ⟨_, hz, hz'⟩ := (hp.boundary_class (hax ι)).mp (hbx ι)
  obtain ⟨z, hz0, rfl⟩ := (hg.bijOn_Z ι).surjOn hz
  refine ⟨z, hz0, ?_⟩
  rw [← ha', ← hb', ← he' _ hz0, ← hg']
  apply GLmap_injective ι ι.injective
  rw [map_mul, loc_alpha]
  exact congrFun hz' g'

lemma Cyclic.matches (h : Cyclic c a b) (hp : c.ModGood p) (hb : Cocycle c b)
    {x} (ha : Matches c a p x) : Matches c b p x := by
  intro ι
  let A := locCochain ι a
  let B := locCochain ι b
  have hpt (g) : ∃ z ∈ c.Z (Qpbar p), (A * delta z) g = B g := by
    obtain ⟨z, hz, he⟩ := h (resQ ι g)
    refine ⟨_, (hp.isogeny _).map_mem_Z ι hz, ?_⟩
    have hi := congrArg (GLm ι) he
    rw [map_mul, loc_alpha] at hi
    exact hi
  obtain ⟨g, hg⟩ := exists_geoFrob p.val
  obtain ⟨z, hz, hz'⟩ := hpt g
  have hbd (u) (hu : u ∈ c.Z (Qpbar p)) : A * delta u ∈ c.boundary p x :=
    (hp.boundary_class (ha ι)).mpr ⟨u, hu, rfl⟩
  let D := A * delta z
  change D g = B g at hz'
  change B ∈ _
  have hd : D ∈ c.boundary p x := hbd z hz
  have hc : Continuous B := by
    refine continuous_iff_continuousAt.mpr (fun s ↦ ?_)
    refine continuousAt_const (y := B s) |>.congr ?_
    filter_upwards [((continuous_resQ ι).tendsto s).eventually (hb.loc _)]
      with t ht using congrArg (GLm ι) ht.symm
  suffices D = B from this ▸ hd
  have onI (i) (hi : i ∈ inertia p) : D i = B i := by
    obtain ⟨u, hu, hu'⟩ := hpt i
    rw [← hu', hp.boundary_inertia (hbd u hu) hi]
    exact hp.boundary_inertia hd hi
  have step (t) (ht : D t = B t) : D (g*t) = B (g*t) := by
    rw [boundary_cocycle hd, hz', ht]
    unfold B locCochain
    rw [map_mul (resQ ι), hb.mul, map_mul, res_map_GL]
  funext σ
  refine closure_minimal ?_ (isClosed_eq (boundary_continuous hd) hc)
    (unram_factor_dense hg σ)
  rintro _ ⟨n, i, hi, rfl⟩
  induction n with
  | zero => simpa using onI i hi
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact step _ ih

/-! ## Removing the exceptional prime

We first use Hermite qualitatively so as to simultaneously control all
the boundaries in a Galois neighborhood.
-/

lemma eventually_large (b : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, b < p.val := by
  rw [eventually_cofinite]
  simp only [not_lt]
  exact (finite_Iic b).preimage
    (f := fun p : Nat.Primes ↦ p.val) Subtype.val_injective.injOn

variable [NumberField K] [Arith.Hermite]

private lemma boundary_eventually (hρ : IsRep G ρ)
    (hu : ∀ᶠ p in cofinite, UnramifiedAt ρ p) (c : Cover G) (σ : GK K) :
    ∀ᶠ τ in nhds σ, ∀ p, c.ModGood p → GeneratedAt c ρ p →
      c.boundary p (localRep ρ p σ) = c.boundary p (localRep ρ p τ) := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp hu).image (fun p ↦ p.val)).bddAbove
  have hfinite := Arith.Hermite.finite K b (c.Z qbar).ncard
  have he (H : Subgroup (GK K)) (hH : IsOpen (H : Set (GK K))) :
      ∀ᶠ τ in nhds σ, σ⁻¹ * τ ∈ H :=
    (hH.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [hfinite.eventually_all.mpr (fun H hH ↦ he H hH.1)]
    with τ hτ p hp hgen
  let L := (inertiaImage ρ p).topologicalClosure
  have hl : c.star ℤ_[p] = (L : Set (GL n ℤ_[p])) := hgen.symm
  let H := L.comap (localRep ρ p)

  obtain ⟨hf, hi⟩ := hp.index_le (fun i : GK K ⧸ H => hρ.localRep_mem p i.out) (by
    intro i j hij hm
    rw [hl, ← map_inv, ← map_mul] at hm
    exact hij (i.out_eq.symm.trans ((QuotientGroup.eq.mpr hm).trans j.out_eq)))
  have : H.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hf
  rw [hp.boundary_eq_iff (hρ.localRep_mem p σ), hl, ← map_inv, ← map_mul]
  refine hτ H ⟨H.isOpen_of_isClosed_of_finiteIndex
    (isClosed_closure.preimage (hρ.continuous_localRep p)), hi,
    fun r hr ι i him ↦ ?_⟩
  have hi' : resK K ι i ∈ globalInertia K r :=
    inertiaAt_le r ι ((mem_inertiaAt r ι).mpr ⟨i, him, rfl⟩)
  change localRep ρ p _ ∈ L
  by_cases h : p = r
  · subst r
    exact subset_closure (s := (inertiaImage ρ p : Set (GL n ℤ_[p]))) ⟨_, hi', rfl⟩
  · have hun : UnramifiedAt ρ r := by
      by_contra hn
      exact hr.not_ge (hb ⟨_, hn, rfl⟩)
    rw [show localRep ρ p (resK K ι i) = 1 from hun p h hi']
    exact L.one_mem

/-- Existence of global matching cocycles in the hypotheses of
`GlobalAlgorithm`. -/
lemma exists_match [StructureTheory] [FrobeniusDensity]
    (b : ℕ) (hg : c.GenericGood) (hm : ∀ p : Nat.Primes, b < p.val → c.ModGood p)
    (hρ : IsRep G ρ) (ha : OrbitAgreement G ρ)
    (hu : ∀ᶠ p in cofinite, UnramifiedAt ρ p)
    (hgen : ∀ p : Nat.Primes, b < p.val → GeneratedAt c ρ p)
    (σ : GK K) :
    ∃ a, Cocycle c a ∧ ∀ p : Nat.Primes, b < p.val → Matches c a p (localRep ρ p σ) := by
  obtain ⟨U, hsub, hU, hσ⟩ := mem_nhds_iff.mp (boundary_eventually hρ hu c σ)
  let P (a : GQ → GL (Fin c.m) qbar) (p) := Matches c a p (localRep ρ p σ)
  have step (ℓ : Nat.Primes) : ∃ a, Cocycle c a ∧ (∀ᶠ p in cofinite, P a p) ∧
      (b < ℓ.val → P a ℓ) := by
    obtain ⟨τ, hτ, r, a, hr, hc, he⟩ := exists_match_except hg hρ ha hU ⟨σ, hσ⟩ ℓ
    have hP (p : Nat.Primes) (hp : b < p.val) (hne : p ≠ r) : P a p := by
      intro ι
      rw [hsub hτ p (hm p hp) (hgen p hp)]
      exact he p hne ι
    refine ⟨a, hc, ?_, fun h ↦ hP _ h (Ne.symm hr)⟩
    filter_upwards [eventually_large b, eventually_cofinite_ne r] using hP
  obtain ⟨a, hca, hea, -⟩ := step ⟨2, Nat.prime_two⟩
  refine ⟨a, hca, fun p hp ↦ ?_⟩
  obtain ⟨a', hca', hea', he⟩ := step p
  refine (cyclic_of_matches hg hca' hca ?_).matches (hm p hp) hca (he hp)
  filter_upwards [eventually_large b, hea', hea] with q hq h' h using ⟨hm q hq, _, h', h⟩

end Global

end OAI.NumberTheory.Transcendence.MumfordTate.J
