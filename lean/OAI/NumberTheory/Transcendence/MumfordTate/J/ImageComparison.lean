module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageAlgebra
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageGerm

/-!
# Adelic comparison for the exact image theorem

* Integral tuples identify with matrices over Ẑ, an open compact
  subgroup of the finite-adelic matrices.
* For any correct image description, the adelic comparison holds,
  including commensurability with the projection of a compact open
  subgroup upstairs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Filter Topology Matrix Groups Arith.Local
open scoped Adeles

variable {n : Type} [DecidableEq n] [Fintype n]

attribute [local instance] matrix_compactSpace

lemma joint_af : JointTest (fun p => (afEval p).toRingHom) :=
  fun _ _ h => RestrictedProduct.ext _ _ h

lemma joint_proj : JointTest ZHat.proj := fun _ _ h => funext h

def tupleHom : GL n ZHat →* IntTuples n :=
  MonoidHom.pi proj

lemma tuple_bijective : Function.Bijective (tupleHom (n := n)) := by
  refine ⟨fun _ _ h => joint_proj.gl (congrFun h), fun x => ?_⟩
  obtain ⟨y,-,h⟩ := joint_proj.descend x (fun i p => glEntries (x p) i) (fun _ _ => rfl)
  exact ⟨y, funext h⟩

lemma tuple_continuous : Continuous (tupleHom (n := n)) :=
  continuous_pi continuous_proj

def tupleEquiv : GL n ZHat ≃ₜ* IntTuples n :=
  let e := MulEquiv.ofBijective tupleHom tuple_bijective
  ⟨e, tuple_continuous, (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
    tuple_continuous).symm.continuous⟩

lemma openEmbedding_af : IsOpenEmbedding (GeneralLinearGroup.map (n := n) afMap) :=
  openEmbedding_GLmap _ openEmbedding_afMap

def toAf : IntTuples n →* GL n AF :=
  (GeneralLinearGroup.map afMap).comp tupleEquiv.symm.toMulEquiv.toMonoidHom

lemma openEmbedding_toAf : IsOpenEmbedding (toAf (n := n)) :=
  openEmbedding_af.comp tupleEquiv.symm.toHomeomorph.isOpenEmbedding

lemma eval_toAf (p : Nat.Primes) (x : IntTuples n) :
    GeneralLinearGroup.map (afEval p).toRingHom (toAf x) = rationalize p (x p) :=
  congrArg (rationalize p) (congrFun (tupleEquiv.apply_symm_apply x) p)

variable {G : Model n} {c : Cover G}

lemma Model.mem_toAf (x : IntTuples n) :
    toAf x ∈ G.pts AF ↔ ∀ p : Nat.Primes, x p ∈ G.pts ℤ_[p] := by
  refine joint_af.mem.trans (forall_congr' fun p => ?_)
  rw [eval_toAf]
  exact G.map_mem_iff _ PadicInt.isOpenEmbedding_coe.injective

lemma Model.Good.af (h : G.Good) : G.IsGroup AF := joint_af.isGroup h.isGroup_Qp

lemma Cover.Good.af (h : c.Good) : c.IsHom AF := joint_af.isHom h.isHom_Qp

lemma Cover.Good.integral (h : c.Good) : c.IsHom ZHat :=
  joint_proj.isHom h.isHom_Zp

lemma Cover.Good.star_integral (h : c.Good) (x) :
    x ∈ c.star ZHat ↔ ∀ p : Nat.Primes, proj p x ∈ c.star ℤ_[p] := by
  constructor
  · rintro ⟨y,hy,rfl⟩ p
    exact ⟨_, c.H.map_mem _ hy, (h.integral.q_map _ hy)⟩
  · intro hx
    choose z hz e using hx
    obtain ⟨y,rfl⟩ := tuple_bijective.2 z
    have ym := joint_proj.mem.mpr hz
    exact ⟨y, ym, joint_proj.gl fun p => (h.integral.q_map _ ym).symm.trans (e p)⟩

namespace Model

def integralSubgroup (G : Model n) : Subgroup (G.group AF) :=
  (GeneralLinearGroup.map afMap).range.subgroupOf _

lemma integral_open : IsOpen (SetLike.coe G.integralSubgroup) :=
  Subgroup.subgroupOf_isOpen _ _ openEmbedding_af.isOpen_range

lemma Good.integral_compact (h : G.Good) : IsCompact (SetLike.coe G.integralSubgroup) := by
  have hc : IsClosed (SetLike.coe (G.group AF)) := h.af.coe.symm ▸ G.isClosed_pts
  exact hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_range openEmbedding_af.continuous)

end Model

lemma Cover.Good.map_integral (h : c.Good) :
    c.H.integralSubgroup.map ((G.group AF).subtype.comp h.af.hom) =
      h.integral.starGroup.map (GeneralLinearGroup.map afMap) := by
  ext
  constructor
  · rintro ⟨z,⟨y,ey⟩,rfl⟩
    change _ = z.val at ey
    have ym : y ∈ c.H.pts ZHat := (c.H.map_mem_iff _ openEmbedding_afMap.injective).mp
      (ey.symm ▸ h.upstairs.af.mem.mp z.prop)
    exact ⟨_, ⟨y, ym, rfl⟩, (h.integral.q_map _ ym).symm.trans (congrArg c.q ey)⟩
  · rintro ⟨_,⟨y,ym,rfl⟩,rfl⟩
    exact ⟨⟨_, c.H.pts_subset (c.H.map_mem _ ym)⟩, ⟨_, rfl⟩, h.integral.q_map _ ym⟩

variable {K : IntermediateField ℚ ℂ} {ρ : GK K →* GL n ZHat}
  {b a : ℕ} {l : List (Row c)}

lemma IsRep.mem_integral (h : IsRep G ρ) (σ) : ρ σ ∈ G.pts ZHat :=
  joint_proj.mem.mpr (fun p => h.localRep_mem p σ)

lemma ImageDescription.integral_germ (d : ImageDescription ρ c b a l) :
    ∀ᶠ x in 𝓝 (1 : GL n ZHat), x ∈ ρ.range ↔ x ∈ c.star ZHat := by
  have h := tuple_continuous (n := n) |>.tendsto 1
  rw [map_one] at h
  filter_upwards [h.eventually d.germ] with x hx
  refine Iff.trans ?_ (hx.trans (d.good.star_integral x).symm)
  exact exists_congr fun _ => tuple_bijective.1.eq_iff.symm

lemma ImageDescription.integral_comm (d : ImageDescription ρ c b a l) :
    ρ.range.Commensurable d.good.integral.starGroup :=
  (comm_germ (isCompact_range d.rep.continuous) d.good.integral.isCompact_star).mpr
    d.integral_germ

theorem ImageDescription.comparison (d : ImageDescription ρ c b a l) :
    AdelicComparison ρ c where
  hom := d.good.af
  continuous := openEmbedding_af.continuous.comp d.rep.continuous
  mem σ := G.map_mem _ (d.rep.mem_integral σ)
  commensurable := by
    refine ⟨_, Model.integral_open, d.good.upstairs.integral_compact, ?_⟩
    rw [d.good.map_integral, adelicRep, MonoidHom.range_comp]
    exact comm_map d.integral_comm _

lemma adelicOpen_iff (h : G.Good) :
    AdelicOpen G ρ ↔ ∀ᶠ x in 𝓝 (1 : GL n AF), x ∈ G.group AF → x ∈ (adelicRep ρ).range := by
  rw [← open_subgroupOf_iff, AdelicOpen, ← h.af.coe]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.J
