module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Power
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthLayers
import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageFormula
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Transcendence.Arith.Relative

/-!
# The germ of the adelic image

Consequence of any correct image description of theorem J, paper 1:
near 1 the image coincides with the projection of integral tuples
upstairs. (Equivalently commensurability, for compact subgroups.)
Used both for the openness criterion and for the later lifting theorem.

This includes the local openness of G* (star, the image of
integral points of the cover) at all primes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Filter Topology Matrix Groups Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Model n} {c : Cover G}

lemma openEmbedding_GLmap {R S : Type} [CommRing R] [CommRing S]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [TopologicalSpace S] [T2Space S]
    (f : R →+* S) (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (GeneralLinearGroup.map (n := n) f) := by
  let G : Model n := ⟨[]⟩
  have all (T : Type) [CommRing T] : G.pts T = Set.univ := by ext; simp [G, Model.pts]
  let e (T : Type) [CommRing T] [TopologicalSpace T] : G.pts T ≃ₜ GL n T :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, (all T).symm ▸ Set.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((e S).isOpenEmbedding.comp (G.openEmbedding f hf)).comp (e R).symm.isOpenEmbedding

lemma openEmbedding_rationalize (p : Nat.Primes) :
    IsOpenEmbedding (rationalize (n := n) p) :=
  openEmbedding_GLmap _ PadicInt.isOpenEmbedding_coe

namespace Cover

variable {R : Type} [CommRing R]

def IsHom.starGroup (h : c.IsHom R) : Subgroup (GL n R) where
  carrier := c.star R
  one_mem' := ⟨_, h.source.one_mem, h.q_one⟩
  mul_mem' := by
    rintro _ _ ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
    exact ⟨_, h.source.mul_mem hx hy, h.q_mul hx hy⟩
  inv_mem' := by
    rintro _ ⟨_,hx,rfl⟩
    exact ⟨_, h.source.inv_mem hx, h.q_inv hx⟩

variable {A : Type} [CommRing A] {N : ℕ} {a : c.PowerPoly A}

lemma PowerSpec.continuous_eval [Algebra A R] [TopologicalSpace R] [IsTopologicalRing R]
    (P : c.PowerSpec R N a) :
    Continuous (fun x : G.pts R => P.eval x.prop) := by
  refine (continuous_GL_iff _).mpr fun i => ?_
  exact ((MvPolynomial.map (algebraMap A R) (a i)).continuous_eval.comp
    (continuous_glEntries.comp continuous_subtype_val)).congr fun x => by
      rw [Function.comp_apply, Function.comp_apply, P.entries,
        MvPolynomial.eval_map, MvPolynomial.aeval_def]

variable (p : Nat.Primes)

lemma PowerCert.padic {a : c.PowerPoly ℚ} (ha : c.PowerCert N a)
    (h : c.Isogeny ℂ) : c.PowerSpec ℚ_[p] N a :=
  ha.of_embedding h { stdEmb p with commutes' := fun x => by simp }
    (stdEmb p).injective

lemma Good.pow_star (h : c.Good) :
    ∀ᶠ x in 𝓝 (1 : GL n ℤ_[p]), x ∈ G.pts ℤ_[p] → x ^ (c.Z ℂ).ncard ∈ c.star ℤ_[p] := by
  obtain ⟨a,ha⟩ := h.iso.powerCert
  have P := ha.padic p h.iso
  have iz := h.isHom_Zp p
  have hm := openEmbedding_rationalize (n := Fin c.m) p
  have hx {x} (hx : x ∈ G.pts ℤ_[p]) : rationalize p x ∈ G.pts ℚ_[p] := G.map_mem _ hx
  let x₁ : G.pts ℤ_[p] := ⟨1, iz.target.one_mem⟩
  let f (x : G.pts ℤ_[p]) := P.eval (hx x.prop)
  have fc : Continuous f := P.continuous_eval.comp (G.openEmbedding_padic p).continuous
  have e : f x₁ = 1 := by simp only [f, x₁, map_one, P.eval_one]
  refine eventually_nhdsWithin_iff.mp ((eventually_nhds_subtype_iff _ x₁ _).mp ?_)
  filter_upwards [(fc.tendsto x₁) (hm.isOpen_range.mem_nhds ⟨1, by rw [map_one, e]⟩)] with x hy
  obtain ⟨y,ey⟩ := hy
  change rationalize p y = _ at ey
  have ym : y ∈ c.H.pts ℤ_[p] :=
    (c.H.map_mem_iff PadicInt.Coe.ringHom PadicInt.isOpenEmbedding_coe.injective).mp
      (show rationalize p y ∈ _ from ey.symm ▸ P.eval_mem _)
  refine ⟨y, ym, (openEmbedding_rationalize p).injective ?_⟩
  rw [map_pow, ← P.q_eval (hx x.prop)]
  exact (iz.q_map PadicInt.Coe.ringHom ym).symm.trans (congrArg c.q ey)

lemma Good.germ_star (h : c.Good) :
    ∀ᶠ x in 𝓝 (1 : GL n ℤ_[p]), x ∈ G.pts ℤ_[p] ↔ x ∈ c.star ℤ_[p] := by
  have iz := h.isHom_Zp p
  have hd : slopeDim p (G.group ℤ_[p]) ≤ slopeDim p iz.starGroup :=
    slopeDim_le_of_pow_mem p h.iso.order_pos.ne' ((h.pow_star p).mono
      fun _ e hx => e (iz.target.mem.mp hx))
  obtain ⟨a,ha,ea⟩ := ((eventually_ge_atTop 2).and (layerIndex_eventually p iz.starGroup)).exists
  have hs : iz.starGroup ≤ G.group ℤ_[p] := fun _ hx => G.pts_subset (iz.star_subset hx)
  have hc : IsClosed (SetLike.coe iz.starGroup) := iz.isCompact_star.isClosed
  have hfull := depth_full p (Or.inl ha) hc hs (ea.symm ▸ Nat.pow_le_pow_right p.prop.pos hd)
  filter_upwards [(depth_isOpen p n a).mem_nhds (depth ..).one_mem] with x hx
  exact ⟨fun hm => hfull ⟨G.pts_subset hm,hx⟩,fun hm => iz.star_subset hm⟩

end Cover

lemma Cover.ModGood.boundary_one_iff {p} (h : c.ModGood p) (x) :
    c.boundary p 1 = c.boundary p x ↔ x ∈ c.star ℤ_[p] := by
  simpa using h.boundary_eq_iff (x' := x) h.zp.target.one_mem

lemma Row.germ_piece (w : Row c) (b a) (ι : Embeddings)
    (hc : c.Good) (m : ∀ p : Nat.Primes, b < p.val → c.ModGood p) :
    ∀ᶠ x in 𝓝 (1 : IntTuples n),
      x ∈ w.piece b a ι ↔ 1 ∈ w.piece b a ι ∧ ∀ p : Nat.Primes, x p ∈ c.star ℤ_[p] := by
  have near p := ((continuous_apply p).tendsto (1 : IntTuples n)).eventually
    (hc.germ_star p)
  by_cases trivial_loc : ∀ p : Nat.Primes, b < p.val → w.loc (ι p) ∈ c.boundary p 1
  case neg =>
    push Not at trivial_loc
    obtain ⟨p,hp,e⟩ := trivial_loc
    filter_upwards [near p] with x hx
    refine iff_of_false (fun h => e ?_) (fun h => e (h.1.2 p hp).2)
    obtain ⟨hg,hb⟩ := h.2 p hp
    rw [((m p hp).boundary_one_iff _).mpr (hx.mp hg)]
    exact hb
  filter_upwards [eventually_all.mpr (fun p : Bad b => near p.1), eventually_all.mpr
    (fun p : Bad b => (continuous_apply p.1).tendsto (1 : IntTuples n)
      ((depth_isOpen p.1 n a).mem_nhds (depth ..).one_mem))] with x hx hy
  have eq (p : Bad b) : (redPow p.1 a (x p.1)).val = (redPow p.1 a (1 : GL n _)).val :=
    congrArg Units.val (by rw [map_one]; exact hy p)
  have one (p : Nat.Primes) := (hc.isHom_Zp p).target.one_mem
  constructor
  · rintro ⟨⟨h, z,hz,hz'⟩, g⟩
    refine ⟨⟨⟨fun _ => one _, z, hz, fun p => (eq p).symm.trans (hz' p)⟩,
      fun p hp => ⟨one p, trivial_loc p hp⟩⟩, fun p => ?_⟩
    rcases le_or_gt p.val b with hp|hp
    · exact (hx ⟨p,hp⟩).mp (h _)
    · exact ((m p hp).boundary_one_iff _).mp
        ((m p hp).boundary_eq_of_mem (trivial_loc p hp) (g p hp).2)
  · rintro ⟨⟨⟨-,z,hz,hz'⟩, -⟩, hs⟩
    have g (p : Nat.Primes) := (hc.isHom_Zp p).star_subset (hs p)
    refine ⟨⟨fun _ => g _, z, hz, fun p => (eq p).trans (hz' p)⟩, fun p hp => ⟨g p,?_⟩⟩
    exact (((m p hp).boundary_one_iff _).mpr (hs p)) ▸ trivial_loc p hp

variable {K : IntermediateField ℚ ℂ} {ρ : GK K →* GL n ZHat}
  {b a : ℕ} {l : List (Row c)}

lemma ImageDescription.good (d : ImageDescription ρ c b a l) : c.Good := by
  obtain ⟨p,h,p'⟩ := Nat.exists_infinite_primes (b+1)
  exact (d.mod_good ⟨p,p'⟩ h).good

theorem ImageDescription.germ (d : ImageDescription ρ c b a l) :
    ∀ᶠ x in 𝓝 (1 : IntTuples n),
      x ∈ (jointRep ρ).range ↔ ∀ p : Nat.Primes, x p ∈ c.star ℤ_[p] := by
  let ι : Embeddings := fun p => (IsAlgClosed.lift (R := ℚ)).toRingHom
  filter_upwards [l.finite_toSet.eventually_all.mpr
    (fun w _ => w.germ_piece b a ι d.good d.mod_good)] with x hx
  have formula (y) : y ∈ (jointRep ρ).range ↔ ∃ w ∈ l, y ∈ w.piece b a ι :=
    (iff_of_eq (congrArg (y ∈ ·) (d.formula ι))).trans (by simp)
  rw [formula]
  constructor
  · rintro ⟨w,hw,h⟩
    exact ((hx w hw).mp h).2
  · intro h
    obtain ⟨w,hw,e⟩ := (formula 1).mp (one_mem _)
    exact ⟨w,hw,(hx w hw).mpr ⟨e,h⟩⟩

/-! ## Group germs via commensurability -/

section

variable {X Y : Type*} [Group X] [Group Y] {U V : Subgroup X}

lemma rel_map (h : U.relIndex V ≠ 0) (f : X →* Y) :
    (U.map f).relIndex (V.map f) ≠ 0 := by
  rw [← Subgroup.relIndex_comap]
  exact fun e => h (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) e)

lemma comm_map (h : U.Commensurable V) (f : X →* Y) :
    (U.map f).Commensurable (V.map f) :=
  ⟨Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (rel_map (Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp h.1) f),
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (rel_map (Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp h.2) f)⟩

variable [TopologicalSpace X] [IsTopologicalGroup X]

lemma open_subgroupOf_iff :
    IsOpen (SetLike.coe (U.subgroupOf V)) ↔ ∀ᶠ x in 𝓝 (1 : X), x ∈ V → x ∈ U := by
  have eq := ((eventually_nhds_subtype_iff (SetLike.coe V) (1 : V) (· ∈ U)).trans
    eventually_nhdsWithin_iff)
  exact ⟨fun h => eq.mp (h.mem_nhds (one_mem _)),
    fun h => Subgroup.isOpen_of_mem_nhds _ (eq.mpr h)⟩

lemma rel_germ (hU : IsClosed (SetLike.coe U)) (hV : IsCompact (SetLike.coe V)) :
    U.relIndex V ≠ 0 ↔ ∀ᶠ x in 𝓝 (1 : X), x ∈ V → x ∈ U := by
  rw [← open_subgroupOf_iff, Subgroup.relIndex, ← Subgroup.finiteIndex_iff]
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  exact ⟨fun _ => Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (hU.preimage continuous_subtype_val),
    fun h => Subgroup.finiteIndex_iff_finite_quotient.mpr
      (Subgroup.quotient_finite_of_isOpen _ h)⟩

lemma comm_germ [T2Space X] (hU : IsCompact (SetLike.coe U)) (hV : IsCompact (SetLike.coe V)) :
    U.Commensurable V ↔ ∀ᶠ x in 𝓝 (1 : X), x ∈ U ↔ x ∈ V := by
  simp_rw [Subgroup.Commensurable, Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
    rel_germ hU.isClosed hV, rel_germ hV.isClosed hU]
  simp only [iff_iff_implies_and_implies, eventually_and]
  exact ⟨And.symm, And.symm⟩

lemma germ_range [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X →* Y) (hf : Continuous f) {s : Set X} (hs : s ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 (1 : Y), y ∈ f.range → ∃ x ∈ s, f x = y := by
  have hc : Continuous f.rangeRestrict := hf.subtype_mk _
  have ho := (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (hc.isClosedMap.isQuotientMap hc f.rangeRestrict_surjective)).isOpenMap
  refine eventually_nhdsWithin_iff.mp
    ((eventually_nhds_subtype_iff _ (1 : f.range) _).mp ?_)
  have := ho.image_mem_nhds hs
  rw [map_one] at this
  filter_upwards [this]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,rfl⟩

end

/-! ## Using the germ over finite extensions -/

theorem ImageDescription.germ_base (d : ImageDescription ρ c b a l)
    {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L) :
    ∀ᶠ x in 𝓝 (1 : IntTuples n),
      x ∈ ((jointRep ρ).comp (Subgroup.inclusion (GK_antitone h))).range ↔
        ∀ p : Nat.Primes, x p ∈ c.star ℤ_[p] := by
  have hL := (@isOpen_GKrel K L _).mem_nhds (one_mem _)
  filter_upwards [d.germ, germ_range (jointRep ρ) d.rep.continuous_joint hL] with x hx hB
  refine Iff.trans ⟨?_, ?_⟩ hx
  · rintro ⟨σ,hσ⟩; exact ⟨_,hσ⟩
  · intro e
    obtain ⟨σ,hσ,e⟩ := hB e
    exact ⟨⟨_,hσ⟩, e⟩

/-- Turn near-coincidence with a product into an exact product
(with finite-coordinate neighborhood restrictions), after finite extension. -/
theorem rectangularize [NumberField K] (r : GK K →* IntTuples n)
    (hr : Continuous r) (s : ∀ p : Nat.Primes, Set (GL n ℤ_[p]))
    (hgerm : ∀ᶠ x in 𝓝 (1 : IntTuples n), x ∈ r.range ↔ ∀ p, x p ∈ s p) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L)
      (D : ∀ p : Nat.Primes, Subgroup (GL n ℤ_[p])),
      (∀ᶠ p in cofinite, D p = ⊤) ∧ (∀ p, IsOpen (SetLike.coe (D p))) ∧
      ∀ x : IntTuples n,
        x ∈ (r.comp (Subgroup.inclusion (GK_antitone h))).range ↔
        ∀ p, x p ∈ s p ∧ x p ∈ D p := by
  classical
  rw [nhds_pi] at hgerm
  obtain ⟨I,hI,t,ht,ht'⟩ := Filter.mem_pi.mp hgerm
  choose m _ hm using fun p => (depth_basis p n).mem_iff.mp (ht p)
  let U := Subgroup.pi I (fun p => depth p n (m p))
  have hu : IsOpen (SetLike.coe U) := isOpen_set_pi hI fun _ _ => depth_isOpen ..
  obtain ⟨L,hL,h,e⟩ := exists_GKrel_eq (U.comap r) (hu.preimage hr)
  refine ⟨L, hL, h, (fun p => if p ∈ I then depth p n (m p) else ⊤), ?_, ?_, fun x => ?_⟩
  · filter_upwards [hI.compl_mem_cofinite] with p hp using ite_eq_right hp
  · intro p
    beta_reduce
    split
    · exact depth_isOpen ..
    · exact isOpen_univ
  · have u (σ : GK K) : r σ ∈ U ↔ (σ : GQ) ∈ GK L := by
      change σ ∈ U.comap r ↔ σ ∈ GKrel K L
      rw [e]
    have germ (x : IntTuples n) (hx : x ∈ U) : x ∈ r.range ↔ ∀ p, x p ∈ s p :=
      ht' fun p hp => hm p (hx p hp)
    constructor
    · rintro ⟨σ,rfl⟩ p
      have hx := (u (Subgroup.inclusion (GK_antitone h) σ)).mpr σ.prop
      refine ⟨(germ _ hx).mp ⟨_,rfl⟩ p,?_⟩
      beta_reduce
      split
      · exact hx p ‹_›
      · trivial
    · intro hs
      have hx : x ∈ U := fun p hp => by
        change x p ∈ depth p n (m p)
        simpa only [ite_eq_left hp] using (hs p).2
      obtain ⟨σ,rfl⟩ := (germ x hx).mpr fun p => (hs p).1
      exact ⟨⟨_, (u σ).mp hx⟩, rfl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J
