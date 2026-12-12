module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageGerm

import OAI.NumberTheory.Transcendence.Groups.Lie.Nil
import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-!
# Lifting unipotent inertia elements

One §J-lift (globalization). Through the reported isogeny:

* Every liftable unipotent element of G(ℚp) has a **unique
  unipotent** lift (among the rational lifts). Use Jordan decomposition
  and absence of nontrivial unipotents of finite order in char 0.
* On a unipotent subgroup these lifts are multiplicative: unipotent
  lifts belong to the identity component of the Zariski closure of
  the preimage, which contains no other lifts.
* Sufficiently close to the identity, all elements upstairs lifting unipotents
  are unipotent.

For p of good reduction, the unipotent lift on a
unipotent subgroup of the image of integral points is a continuous
lifting homomorphism: restrict to the compact set of integral
unipotent points, on which q is an embedding.

Also finiteness and exponent of kernel at p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global

open J Groups Arith.Local Matrix Filter Topology

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}
variable {p : Nat.Primes}

local notation "gm" => GeneralLinearGroup.map

lemma conj_unip (x : GL n ℚ_[p]) {y : GL n ℚ_[p]} (hy : IsUnip y) : IsUnip (x * y * x⁻¹) := by
  have h := (show IsNilpotent (y.val - 1) from hy).map
    (MulSemiringAction.toRingAut _ (Matrix n n ℚ_[p]) (ConjAct.toConjAct x))
  rw [map_sub,map_one] at h
  exact h

local notation "j" => gm (stdEmb p)

private lemma of_j_unip {y : GL n ℚ_[p]} (hy : IsUnip (j y)) : IsUnip y := by
  have inj : Function.Injective ((stdEmb p).mapMatrix (m := n)) :=
    Matrix.map_injective (stdEmb p).injective
  apply (IsNilpotent.map_iff inj).mp
  rw [map_sub,map_one]
  exact hy

variable (h : c.Good)
include h

lemma map_Z {z} (hz : z ∈ c.Z ℚ_[p]) : j z ∈ c.Z ℂ := by
  simpa only [map_one] using! (h.isHom_Qp p).map_fiber (stdEmb p) hz

lemma finite_Z (p : Nat.Primes) : (c.Z ℚ_[p]).Finite :=
  Set.Finite.of_finite_image (h.iso.finite.subset (Set.image_subset_iff.mpr (fun _ => map_Z h)))
    (GLmap_injective _ (stdEmb p).injective).injOn

lemma central_Z {z} (hz : z ∈ c.Z ℚ_[p]) {y} (hy : y ∈ c.H.pts ℚ_[p]) : Commute z y := by
  apply GLmap_injective _ (stdEmb p).injective
  rw [map_mul, map_mul]
  exact h.iso.central (map_Z h hz) (c.H.map_mem _ hy)

lemma pow_Z {z} (hz : z ∈ c.Z ℚ_[p]) : z ^ (c.Z ℂ).ncard = 1 := by
  apply GLmap_injective _ (stdEmb p).injective
  rw [map_pow,map_one]
  exact Residual.kernel_pow h.iso.toIsHom (map_Z h hz)

open Polynomial in
private lemma ss_Z {z} (hz : z ∈ c.Z ℚ_[p]) : IsSS z.val := by
  have hn := (Set.ncard_pos h.iso.finite).mpr ⟨_,h.iso.one_Z⟩
  rw [isSS_iff_exists_annihilator]
  refine ⟨_, (separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero).squarefree, ?_⟩
  rw [map_sub,map_pow,aeval_X,← Units.val_pow_eq_pow_val,pow_Z h hz]
  simp

lemma unique_unip {x : GL n ℚ_[p]} {y y'} (hy : y ∈ c.fiber x) (hy' : y' ∈ c.fiber x)
    (u : IsUnip y) (u' : IsUnip y') : y = y' := by
  have hz := (h.isHom_Qp p).inv_mul_Z hy hy'
  have comm := central_Z h hz hy.1
  exact inv_mul_eq_one.mp ((jordan_unique (ss_Z h hz) u comm
    (comm.eq.trans (mul_inv_cancel_left _ _))).1.symm.trans u'.ssPart_eq)

variable [StructureTheory]

lemma ssPart_Z {x : GL n ℚ_[p]} {y} (hy : y ∈ c.fiber x)
    (ux : IsUnip x) : ssPart y ∈ c.Z ℚ_[p] := by
  have hom := h.isHom_Qp p
  apply (hom.map_fiber_iff _ (stdEmb p).injective).mp
  rw [← ssPart_map, map_one]
  have hv := hom.map_fiber (stdEmb p) hy
  have T := h.iso.source.closed.theory
  refine ⟨h.iso.source.mem.mp (T.ssPart_mem (c.H.pts_subset hv.1)), ?_⟩
  exact (T.map_ssPart ((G.group ℂ).subtype.comp h.iso.hom) (regular_subtype_val.comp h.iso.regular)
    ⟨_,c.H.pts_subset hv.1⟩).trans ((show IsUnip (c.q _) from hv.2.symm ▸ ux.map _).ssPart_eq)

lemma exists_unip {x : GL n ℚ_[p]} (hx : x ∈ c.star ℚ_[p]) (ux : IsUnip x) :
    ∃ y ∈ c.fiber x, IsUnip y := by
  have hom := h.isHom_Qp p
  obtain ⟨y,hy⟩ := hx
  refine ⟨_,?_,isUnip_uPart y⟩
  simpa only [inv_one, one_mul] using! hom.mul_fiber (hom.inv_fiber (ssPart_Z h hy ux)) hy

private lemma identity_component_unipotent {H : Subgroup (GL (Fin c.m) ℚ_[p])}
    (hu : ∀ y ∈ H, y ∈ c.H.pts ℚ_[p] ∧ IsUnip (c.q y)) :
    let K := zSubgroupClosure (SetLike.coe (H.map j))
    Unipotent (zIdentityComponent K) := by
  intro K
  let S (z : c.Z ℚ_[p]) := {w | IsUnip (j z.val * w)}
  have cl (z) : ZClosed (S z) := zClosed_isUnip.preimage (regular_const.mul regular_id')
  have := (finite_Z h p).to_subtype
  have cov : SetLike.coe K ⊆ ⋃ z, S z := by
    unfold K
    rw [coe_zSubgroupClosure]
    refine zClosure_minimal ?_ (zClosed_iUnion cl)
    rintro _ ⟨y,hy,rfl⟩
    have hz := (h.isHom_Qp p).inv_fiber (ssPart_Z h ⟨(hu y hy).1,rfl⟩ (hu y hy).2)
    rw [inv_one] at hz
    refine Set.mem_iUnion.mpr ⟨⟨_,hz⟩, ?_⟩
    dsimp [S]
    rw [← map_mul]
    exact (isUnip_uPart y).map _
  obtain ⟨z,hz⟩ := (zIrreducible_zIdentityComponent K).subset_iUnion cl
    (fun _ hx => cov (zIdentityComponent_le K hx))
  have one : IsUnip (j z.val * 1) := hz (zIdentityComponent K).one_mem
  rw [mul_one] at one
  have ez := (of_j_unip one).eq_one_of_isSS (ss_Z h z.prop)
  intro w hw
  have u : IsUnip (j z.val * w) := hz hw
  rwa [ez,map_one,one_mul] at u

lemma mul_unip {P : Subgroup (GL n ℚ_[p])} (hu : ∀ x ∈ P, IsUnip x)
    {x₁ x₂ y₁ y₂} (hx₁ : x₁ ∈ P) (hx₂ : x₂ ∈ P)
    (hy₁ : y₁ ∈ c.fiber x₁) (hy₂ : y₂ ∈ c.fiber x₂)
    (u₁ : IsUnip y₁) (u₂ : IsUnip y₂) : IsUnip (y₁ * y₂) := by
  have hom := h.isHom_Qp p
  let H : Subgroup (GL (Fin c.m) ℚ_[p]) := {
    carrier := {y | y ∈ c.H.pts ℚ_[p] ∧ c.q y ∈ P}
    one_mem' := ⟨hom.source.one_mem, by rw [hom.q_one]; exact P.one_mem⟩
    mul_mem' := fun a b => ⟨hom.source.mul_mem a.1 b.1, by
      rw [hom.q_mul a.1 b.1]
      exact P.mul_mem a.2 b.2⟩
    inv_mem' := fun a => ⟨hom.source.inv_mem a.1, by rw [hom.q_inv a.1]; exact P.inv_mem a.2⟩
  }
  let K := zIdentityComponent (zSubgroupClosure (SetLike.coe (H.map j)))
  have u : Unipotent K :=
    identity_component_unipotent h fun _ hy => ⟨hy.1,hu _ hy.2⟩
  have mem {x y} (hx : x ∈ P) (hy : y ∈ c.fiber x) (uy : IsUnip y) : j y ∈ K :=
    (zClosed_zSubgroupClosure _).theory.mem_component
      (subset_zSubgroupClosure _ ⟨_, ⟨hy.1,hy.2.symm ▸ hx⟩, rfl⟩) (uy.map _)
  apply of_j_unip
  rw [map_mul]
  exact u (K.mul_mem (mem hx₁ hy₁ u₁) (mem hx₂ hy₂ u₂))

omit h [StructureTheory] in
lemma closed_unip : IsClosed {x : GL n ℚ_[p] | IsUnip x} := by
  simp_rw [IsUnip,isNilpotent_iff_pow_card]
  exact isClosed_eq ((Units.continuous_val.sub continuous_const).pow _) continuous_const

lemma eventually_unip (p : Nat.Primes) :
    ∀ᶠ y in 𝓝 1, y ∈ c.H.pts ℚ_[p] → IsUnip (c.q y) → IsUnip y := by
  have := (finite_Z h p).to_subtype
  have hz (z : c.Z ℚ_[p]) : ∀ᶠ y in 𝓝 1, IsUnip (z.val * y) → IsUnip y := by
    by_cases e : z.val = 1
    · simp [e]
    have cl := closed_unip.preimage (continuous_const (y := z.val) |>.mul continuous_id')
    have hn := cl.isOpen_compl.mem_nhds (x := 1) (by
      change ¬ IsUnip (z.val * 1)
      rw [mul_one]
      exact fun u => e (u.eq_one_of_isSS (ss_Z h z.prop)))
    filter_upwards [hn] with _ hn u
    exact (hn u).elim
  filter_upwards [eventually_all.mpr hz] with y hz hy u
  have hm := (h.isHom_Qp p).inv_fiber (ssPart_Z h ⟨hy,rfl⟩ u)
  rw [inv_one] at hm
  exact hz ⟨_,hm⟩ (isUnip_uPart y)

omit [StructureTheory] in
lemma star_rat {x} (hx : x ∈ c.star ℤ_[p]) : rationalize p x ∈ c.star ℚ_[p] := by
  obtain ⟨y,hy⟩ := hx
  exact ⟨rationalize p y, (h.isHom_Zp p).map_fiber _ hy⟩

omit h

omit [StructureTheory] in
lemma integral_lift (hg : c.ModGood p) {x y} (hy : y ∈ c.fiber (rationalize p x)) :
    ∃ z ∈ c.fiber x, rationalize p z = y := by
  let i := algebraMap ℚ_[p] (Qpbar p)
  have hi : gm i y ∈ c.fiber (gm (Zp_Qpbar p) x) :=
    (hg.good.isHom_Qp p).map_fiber i hy
  have d : Cover.delta (gm i y) = 1 := by
    funext g
    exact inv_mul_eq_one.mpr (Units.ext (Matrix.ext fun _ _ => (g.commutes _).symm))
  obtain ⟨z,hz⟩ := Cover.of_delta_one (hg.fiber_int hi) d
  exact ⟨z, (hg.zp.map_fiber_iff _ (Zp_Qpbar_injective p)).mp (hz.symm ▸ hi),
    GLmap_injective i i.injective hz⟩

lemma unipotent_lifting (hg : c.ModGood p) {X : Type} [Group X] [TopologicalSpace X]
    (ρ : X →* GL n ℚ_[p]) (hc : Continuous ρ)
    (hs : ∀ g, ρ g ∈ rationalize p '' c.star ℤ_[p]) (hu : ∀ g, IsUnip (ρ g)) :
    ∃ r : X →* GL (Fin c.m) ℚ_[p], Continuous r ∧
      ∀ g, r g ∈ c.fiber (ρ g) ∧ IsUnip (r g) := by
  have h := hg.good
  have hom := h.isHom_Qp p
  let S := (rationalize p '' c.H.pts ℤ_[p]) ∩ {y | IsUnip y}
  have cp : IsCompact S :=
    (c.H.isCompact_pts.image (openEmbedding_rationalize p).continuous).inter_right closed_unip
  have sub : S ⊆ c.H.pts ℚ_[p] := by
    rintro _ ⟨⟨z,hz,rfl⟩,-⟩
    exact c.H.map_mem _ hz
  have := isCompact_iff_compactSpace.mp cp
  have emb := (hom.continuousOn_q.mono sub).domRestrict.isClosedEmbedding
    (fun v w e => Subtype.ext (unique_unip h ⟨sub v.prop,rfl⟩ ⟨sub w.prop,e.symm⟩ v.prop.2 w.prop.2))
  have ex (g) : ∃ y : S, y.val ∈ c.fiber (ρ g) := by
    obtain ⟨x,hx,ex⟩ := hs g
    rw [← ex]
    obtain ⟨y,hy,u⟩ := exists_unip h (star_rat h hx) (ex.symm ▸ hu g)
    obtain ⟨z,hz,rfl⟩ := integral_lift hg hy
    exact ⟨⟨_,⟨_,hz.1,rfl⟩,u⟩, hy⟩
  choose f hf using ex
  have u (g) : IsUnip (f g).val := (f g).prop.2
  have un : ∀ x ∈ ρ.range, IsUnip x := by rintro _ ⟨g,rfl⟩; exact hu g
  let r := MonoidHom.mk' (fun g => (f g).val) (fun g g' =>
    unique_unip h (hf (g*g'))
      ((map_mul ρ g g').symm ▸ hom.mul_fiber (hf g) (hf g')) (u _)
      (mul_unip h un ⟨_,rfl⟩ ⟨_,rfl⟩ (hf g) (hf g') (u _) (u _)))
  have cont : Continuous f := emb.isEmbedding.continuous_iff.mpr
    (hc.congr (fun g => (hf g).2.symm))
  exact ⟨r,cont.subtype_val,fun g => ⟨hf g,u g⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global
