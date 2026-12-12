module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageDepth
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import OAI.NumberTheory.Transcendence.Eff.Galois
import OAI.NumberTheory.Transcendence.Eff.Matrix
import OAI.NumberTheory.Transcendence.Eff.ZMod

/-!
# Computing the rows for the adelic image

The formulas including over the final bad set are computable by
grouping by color in one finite image.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Filter Topology Effective Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

/-! ## Compact opens -/

attribute [local instance] matrix_compactSpace

namespace Model

variable {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R]
  [TopologicalSpace S] [T2Space R] [T2Space S]

def ptsMap (G : Model n) (f : R →+* S) (x : G.pts R) : G.pts S :=
  ⟨_, G.map_mem f x.prop⟩

instance (G : Model n) [IsTopologicalRing R] [CompactSpace R] :
    CompactSpace (G.pts R) :=
  isCompact_iff_compactSpace.mp G.isCompact_pts

open Groups in
lemma openEmbedding (G : Model n) [IsTopologicalRing R] [CompactSpace R]
    (f : R →+* S) (hf : IsOpenEmbedding f) : IsOpenEmbedding (G.ptsMap f) := by
  have h : Continuous (G.ptsMap f) :=
    ((continuous_GLmap _ hf.continuous).comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective (G.ptsMap f) :=
    fun _ _ e => Subtype.ext (Units.map_injective (Matrix.map_injective hf.injective)
      (congrArg Subtype.val e))
  refine ⟨(h.isClosedEmbedding hi).isEmbedding, ?_⟩
  rw [show Set.range (G.ptsMap f) =
      ⋂ i, (fun x : G.pts S => glEntries x.val i) ⁻¹' Set.range f from ?_]
  · exact isOpen_iInter_of_finite fun i =>
      hf.isOpen_range.preimage ((continuous_GL_iff _).mp continuous_subtype_val i)
  ext x
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨_, (congrFun (glEntries_map f y.val) i).symm⟩
  · intro hx
    obtain ⟨y,hy⟩ := exists_GL_map f hf.injective x.val hx
    exact ⟨⟨y, (G.map_mem_iff _ hf.injective).mp (by rw [hy]; exact x.prop)⟩,
      Subtype.ext hy⟩

end Model

lemma continuous_redPow (p : Nat.Primes) (a : ℕ) : Continuous (redPow (n := n) p a) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(depth_isOpen p n a).mem_nhds (depth p n a).one_mem] with x hx
  exact Eq.symm hx

lemma Model.openEmbedding_padic (G : Model n) (p : Nat.Primes) :
    IsOpenEmbedding (G.ptsMap (R := ℤ_[p]) PadicInt.Coe.ringHom) :=
  G.openEmbedding _ PadicInt.isOpenEmbedding_coe

lemma Row.compact_open (w : Row c) (b a : ℕ) :
    IsCompact (w.RationalC b a) ∧ IsOpen (w.RationalC b a) := by
  let f := Pi.map (fun p : Bad b => G.ptsMap (R := ℤ_[p.1]) PadicInt.Coe.ringHom)
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.piMap fun p => G.openEmbedding_padic p.1
  let S : Set ((p : Bad b) → G.pts ℤ_[p.1]) :=
    (fun (x : (p : Bad b) → G.pts ℤ_[p.1]) (p : Bad b) => redPow p.1 a (x p).val) ⁻¹'
      {y | ∃ z ∈ w.centers, ∀ p, (y p).val = z.map Nat.cast}
  have hs : IsClopen S :=
    (isClopen_discrete _).preimage (continuous_pi fun p =>
      (continuous_redPow p.1 a).comp (continuous_subtype_val.comp (continuous_apply p)))
  have he : w.RationalC b a = f '' S := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx,hs'⟩,he⟩
      exact ⟨fun p => ⟨_,hx p⟩, hs', funext fun p => Subtype.ext (he p).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_, ⟨fun p => (x p).prop,hx⟩,fun _ => rfl⟩
  rw [he]
  exact ⟨hs.1.isCompact.image hf.continuous, hf.isOpenMap S hs.2⟩

/-! ## Boundary identities -/

namespace Cover.ModGood
variable {p : Nat.Primes} {x : GL n ℤ_[p]}
  {a a' : GQp p → GL (Fin c.m) (Qpbar p)}

lemma boundary_twist (m : c.ModGood p) (ha : a ∈ c.boundary p x) :
    a' ∈ c.boundary p x ↔ ∃ z ∈ c.Z (Qpbar p), ∀ g,
      a' g = z⁻¹ * a g * GeneralLinearGroup.map g.toRingHom z := by
  rw [m.boundary_class ha]
  refine exists_congr fun z => and_congr_right fun hz => ?_
  rw [eq_comm, funext_iff]
  exact forall_congr' fun g => by
    rw [(m.charZero.central hz (m.boundary_Z ha g).1).inv_left.eq, mul_assoc]
    rfl

lemma mem_boundary_reduction (m : c.ModGood p) (hx : x ∈ G.pts ℤ_[p])
    (ha : ∀ g, a g ∈ c.Z (Qpbar p)) :
    a ∈ c.boundary p x ↔ reduceGL p ∘ a ∈ c.residualBoundary p x := by
  have h := m.boundary_bij hx
  refine ⟨fun b => h.mapsTo b, fun e => ?_⟩
  obtain ⟨b,hb,he⟩ := h.surjOn e
  have : b = a := funext fun g =>
    m.reduce_Z.injOn (m.boundary_Z hb g) (ha g) (congrFun he g)
  exact this ▸ hb

end Cover.ModGood

lemma Row.Distinguishable.disjoint {b} {w w' : Row c} (h : w.Distinguishable b w')
    (mod_good : ∀ p : Nat.Primes, b < p.val → c.ModGood p)
    (a : ℕ) (ι : Embeddings) : Disjoint (w.piece b a ι) (w'.piece b a ι) := by
  obtain ⟨p,hp,hd⟩ := h
  exact Set.disjoint_left.mpr fun _ hx hx' => hd (ι p)
    (((mod_good p hp).boundary_twist (hx.2 p hp).2).mp (hx'.2 p hp).2)

/-! ## Correctness criterion for rows -/

variable {K : IntermediateField ℚ ℂ}

def Row.Matches (w : Row c) (b a : ℕ) (ρ : GK K →* GL n ZHat) (P : Palette c) : Prop :=
  ∀ x : BadTuples n b,
    (∃ z ∈ w.centers, ∀ p : Bad b, (redPow p.1 a (x p)).val = z.map Nat.cast) ↔
      ∃ σ, w.B = P.color ρ σ ∧
        ∀ p : Bad b, redPow p.1 a (x p) = redPow p.1 a (localRep ρ p.1 σ)

structure Table (ρ : GK K →* GL n ZHat) (b a : ℕ) (P : Palette c) (l : List (Row c)) : Prop where
  covers (σ) : ∃ w ∈ l, w.B = P.color ρ σ
  painted : ∀ w ∈ l, ∃ σ, w.B = P.color ρ σ
  precision : ∀ w ∈ l, w.Matches b a ρ P
  distinct : l.Pairwise (fun w w' => w.B ≠ w'.B)

variable {ρ : GK K →* GL n ZHat} {d b a : ℕ} {P : Palette c} {w w' : Row c}

namespace Ready

variable (h : Ready c ρ d b) (v : P.Valid b ρ)
include h v

omit h in
lemma loc_mem {σ} (hw : w.B = P.color ρ σ)
    (p : Nat.Primes) (hp : b < p.val) (ι : qbar →+* Qpbar p) :
    w.loc ι ∈ c.boundary p (localRep ρ p σ) := by
  rw [Row.loc, hw]
  exact v.compatible σ p hp ι

lemma joint_mem (m : w.Matches b a ρ P) {σ} (hw : w.B = P.color ρ σ) (ι : Embeddings) :
    jointRep ρ σ ∈ w.piece b a ι :=
  ⟨⟨fun _ => h.rep.localRep_mem _ σ, (m _).mpr ⟨σ,hw,fun _ => rfl⟩⟩,
   fun p hp => ⟨h.rep.localRep_mem p σ, loc_mem v hw p hp _⟩⟩

lemma valid (m : w.Matches b a ρ P) {σ} (hw : w.B = P.color ρ σ) : w.Valid b a where
  color := hw ▸ v.validColor σ
  unramified p hp ι _ hg :=
    (h.spreadAt.mod_good p hp).boundary_inertia (loc_mem v hw p hp ι) hg
  residual_rule p hp ι x hx := by
    have hm := h.spreadAt.mod_good p hp
    exact (and_iff_right hx).trans
      (hm.mem_boundary_reduction hx (hm.boundary_Z (loc_mem v hw p hp ι)))
  open_C := (w.compact_open b a).2
  compact_C := (w.compact_open b a).1
  nonempty ι := ⟨_,h.joint_mem v m hw ι⟩

lemma distinguish {σ τ} (hw : w.B = P.color ρ σ) (hw' : w'.B = P.color ρ τ)
    (hne : w.B ≠ w'.B) : w.Distinguishable b w' := by
  contrapose! hne
  unfold Row.Distinguishable at hne
  push Not at hne
  rw [hw,hw']
  refine v.separate σ τ fun p hp => ?_
  obtain ⟨ι,hι⟩ := hne p hp
  have hm := h.spreadAt.mod_good p hp
  exact hm.boundary_eq_of_mem
    ((hm.boundary_twist (loc_mem v hw p hp ι)).mpr hι)
    (loc_mem v hw' p hp ι)

lemma piece_subset (m : w.Matches b a ρ P) (suff : Sufficient G ρ b a) (ι : Embeddings) :
    w.piece b a ι ⊆ Set.range (jointRep ρ) := by
  rintro x ⟨⟨hx,hz⟩,hg⟩
  obtain ⟨σ,hw,e⟩ := (m _).mp hz
  suffices (jointRep ρ σ)⁻¹ * x ∈ (jointRep ρ).range by
    rw [← mul_inv_cancel_left (jointRep ρ σ) x]
    exact (jointRep ρ).range.mul_mem ⟨σ,rfl⟩ this
  apply tuple_mem h.rep.closed_joint
  intro p
  have hxσ := h.rep.localRep_mem p σ
  rcases lt_or_ge b p.val with hp|hp
  · have hm := h.spreadAt.mod_good p hp
    exact h.goodSingle hp ((hm.boundary_eq_iff hxσ).mp
      (hm.boundary_eq_of_mem (loc_mem v hw p hp _) (hg p hp).2))
  · refine suff p hp _ ⟨(G.group _).mul_mem
      ((G.group _).inv_mem (G.pts_subset hxσ)) (G.pts_subset (hx ⟨p,hp⟩)), ?_⟩
    change redPow p a ((localRep ρ p σ)⁻¹ * x p) = 1
    rw [map_mul, map_inv]
    exact inv_mul_eq_one.mpr (e ⟨p,hp⟩).symm

lemma table_distinct {l} (t : Table ρ b a P l) :
    l.Pairwise (fun w w' => w.Distinguishable b w') := by
  refine t.distinct.imp_of_mem ?_
  intro w w' h1 h2
  obtain ⟨_,hw⟩ := t.painted w h1
  obtain ⟨_,hw'⟩ := t.painted w' h2
  exact h.distinguish v hw hw'

theorem table_image {l} (suff : Sufficient G ρ b a) (t : Table ρ b a P l) :
    ImageDescription ρ c b a l where
  spread := h.spreadAt.spread
  mod_good := h.spreadAt.mod_good
  boundary_surjective := h.spreadAt.surj
  rep := h.rep
  inertia := h.generated
  product := h.goodProduct
  rows w hw := by
    obtain ⟨_,e⟩ := t.painted w hw
    exact h.valid v (t.precision w hw) e
  distinct_localizations := h.table_distinct v t
  disjoint ι := (h.table_distinct v t).imp (fun e => e.disjoint h.spreadAt.mod_good a ι)
  formula ι := by
    apply Set.Subset.antisymm
    · rintro _ ⟨σ,rfl⟩
      obtain ⟨w,hw,e⟩ := t.covers σ
      exact Set.mem_iUnion₂.mpr ⟨w,hw,h.joint_mem v (t.precision w hw) e ι⟩
    · exact Set.iUnion₂_subset fun w hw => h.piece_subset v (t.precision w hw) suff ι

end Ready

/-! ## Computing the table -/

lemma Palette.color_cast {k : ℕ} [NeZero k] (h : P.N ∣ k) (σ) :
    P.paint (GeneralLinearGroup.map (ZMod.castHom h _) (jointMod ρ k σ)) = P.color ρ σ :=
  congrArg _ (cast_jointMod ρ h σ)

lemma cast_center {k : ℕ} [NeZero k] (p : Nat.Primes) (h : p.val ^ a ∣ k) (σ) :
    (((jointMod ρ k σ).val.map ZMod.val).map Nat.cast) =
      (redPow p a (localRep ρ p σ)).val := by
  rw [← jointMod_prime_pow, ← cast_jointMod ρ h]
  ext i j
  exact (map_natCast (ZMod.castHom h (ZMod (p.val^a))) _).symm.trans
    (congrArg _ (ZMod.natCast_zmod_val _))

theorem can_formula [EnumQbar] :
    Can (ALL (K : IntermediateField ℚ ℂ)
      (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (ρ : GK K →* GL n ZHat) (G : Model n),
      finData n ⟶ₑ E.rhoData ρ ⟶ₑ
      INPUT (c : Cover G) (d b : ℕ) (P : Palette c),
      ALL (_ : Ready c ρ d b) (_ : P.Valid b ρ),
        FIND z : ℕ × List (Row c), ImageDescription ρ c b z.1 z.2) := by
  classical
  eff_intro K n _ _ _ ρ G _ oracle (c,hc) d b (P,hP) h v
  eff_obtain a suff := can_sufficient K n ρ G c d b P h v
  iterate 5 eff
  eff_rep at hc
  eff_rep at hP
  let k := P.N * b.factorial ^ a
  have hN : P.N ∣ k := dvd_mul_right ..
  have : NeZero k := ⟨mul_ne_zero P.nz (pow_ne_zero _ (Nat.factorial_ne_zero _))⟩
  eff_have : getE k
  · eff
  eff_obtain l hl := oracle k
  · eff
  let color (g : GL n (ZMod k)) :=
    P.paint (GeneralLinearGroup.map (ZMod.castHom hN _) g)
  let colors := (l.map color).dedup
  let row (B) : Row c :=
    ⟨B,(l.filter (fun g => color g = B)).map (fun g => g.val.map ZMod.val)⟩
  eff_use (a,colors.map row)
  · eff_have : getE row
    · eff_intro B
      eff_change getE (B,(row B).centers)
      unfold row
      eff
    eff
  apply h.table_image v suff
  change ∀ g, _ ↔ ∃ σ, jointMod ρ k σ = g at hl
  have e (σ) : color (jointMod ρ k σ) = P.color ρ σ :=
    Palette.color_cast hN σ
  have mem (B) : B ∈ colors ↔ ∃ σ, B = P.color ρ σ := by
    simp [colors, hl, e, eq_comm]
  constructor
  · intro σ
    exact ⟨_, List.mem_map.mpr ⟨_,(mem _).mpr ⟨σ,rfl⟩,rfl⟩, rfl⟩
  · intro w hw
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hw
    exact (mem B).mp hB
  · intro w hw
    obtain ⟨B,-,rfl⟩ := List.mem_map.mp hw
    have hd (p : Bad b) : p.1.val ^ a ∣ k :=
      dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial p.1.prop.pos p.2) a) (dvd_mul_left ..)
    intro x
    simp only [row, List.mem_map, List.mem_filter, hl, decide_eq_true_eq]
    constructor
    · rintro ⟨_,⟨_,⟨⟨σ,rfl⟩,hc⟩,rfl⟩,hx⟩
      exact ⟨σ,hc.symm.trans (e σ), fun p => Units.ext ((hx p).trans (cast_center _ (hd p) σ))⟩
    · rintro ⟨σ,hc,hx⟩
      exact ⟨_, ⟨_,⟨⟨σ,rfl⟩,(e σ).trans hc.symm⟩,rfl⟩,
        fun p => (congrArg Units.val (hx p)).trans (cast_center _ (hd p) σ).symm⟩
  · exact List.pairwise_map.mpr (List.nodup_dedup _)

end OAI.NumberTheory.Transcendence.MumfordTate.J
