module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Component
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Detection
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.FRep.ScalarOp
public import OAI.NumberTheory.Langlands.GaloisLevel
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.GeomRes

/-! Finite-image argument for components, including continuity on Γ. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open WeightMonodromy

open Filter Topology

namespace Canvas.Ready

open LAG

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
variable {G K : Type} [Group G] [Coord ℂ G] [Group K]
variable {c : Canvas F G K} {ι : QpBar p ≃+* ℂ}
variable [NumberField F] [PeriodRings]
variable [TopologicalSpace G] [TopologicalSpace K]
variable (h : c.Ready ι)
include h

lemma small_of_deg_zero {Y : FRep ℂ G} (hy : c.Rich ι Y 0) (hs : Small (Y.comp c.i)) :
    Small Y := by
  refine hs.subset (Set.range_subset_iff.mpr (fun g => ?_))
  refine zClosure_minimal ?_ ((zClosed_finite hs).preimage hy.alg.regular) (h.dense.mem_zClosure g)
  rintro _ ⟨⟨z, k⟩, rfl⟩
  exact ⟨k, show _ = Y.ρ (c.w z * c.i k) by
    rw [map_mul, hy.deg, zpow_zero, Units.val_one, one_smul, one_mul]
    rfl⟩

variable [RegularGroup ℂ G] [Affine ℂ G]

lemma pieced_r : Function.Surjective (piece.comp c.r) := piece_surj h.r_dense

lemma pieced_i : Function.Surjective (piece.comp c.i) := by
  intro a
  obtain ⟨⟨z, k⟩, (he : piece (c.w z * c.i k) = a)⟩ := piece_surj h.dense a
  rw [map_mul, piece_w, one_mul] at he
  exact ⟨k, he⟩

variable [CompatibleTopology ℂ G] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
variable [GeoAPI] [Joint.CompactGeneration]

omit [Affine ℂ G] in
lemma lift_small {X : FRep ℂ K} (hs : X.Simple) (hc : X.IsContinuous) (sm : Small X) :
    ∃ Y, c.Rich ι Y 0 ∧ X.Iso (Y.comp c.i) ∧ Small Y := by
  obtain ⟨b, Y, hy, e⟩ := h.lift hs hc
  have sq := h.twist (hy.tensor hy) (-b)
  rw [show b + b + 2 * -b = 0 by ring] at sq
  have smy := sm.iso e.symm
  have d := ((h.simple hy).mp (e.simple.mp hs)).dim_pos
  obtain ⟨m, rfl⟩ := Pairing.parity (source_iso ι Y) hy.geom d b (c.tate (-b)) (h.cyclo _)
    (h.small_of_deg_zero sq (by rw [h.twist_i, FRep.comp_tensor]; exact smy.sq))
  have tw := h.twist hy (-m)
  rw [show 2*m + 2 * -m = 0 by ring] at tw
  exact ⟨_, tw, by rwa [h.twist_i], h.small_of_deg_zero tw (by rwa [h.twist_i])⟩

lemma component (x : K) :
    piece (c.i x) = 1 ↔ x ∈ connectedComponent (1 : K) := by
  refine ⟨fun hx => detect_id (fun X hs hc sm => ?_), piece_ct h.i_ct⟩
  obtain ⟨Y, hy, e, s⟩ := h.lift_small hs hc sm
  rw [← map_one X.ρ]
  refine ρ_iso e ?_
  change Y.ρ (c.i x) = Y.ρ (c.i 1)
  rw [map_one, core_finite hy.alg.regular s hx]

lemma local_piece (a : Pieces G) (fr : ∃ᶠ g in 𝓝 (1 : AbsGal F), piece (c.r g) = a) :
    a = 1 := by
  obtain ⟨x, rfl⟩ := h.pieced_i a
  refine (h.component x).mpr (detect_id (fun X hs hc sm => ?_))
  obtain ⟨Y, hy, e, s⟩ := h.lift_small hs hc sm
  have ei := source_iso (c := c) ι Y
  have op := ei.openKer.mp ((hy.geom.isContinuous.openKer_of_finite
    (((s.comp c.r).iso ei).back)).map _)
  obtain ⟨g, (hg : _ = piece (c.i x)), (hg' : Y.ρ (c.r g) = 1)⟩ :=
    (fr.and_eventually op.eventually).exists
  rw [← map_one X.ρ]
  refine ρ_iso e ?_
  have he := core_finite hy.alg.regular s (g := (c.r g)⁻¹ * c.i x) (by simp [hg])
  change Y.ρ (c.i x) = Y.ρ (c.i 1)
  rw [map_one, ← he]
  calc
    _ = Y.ρ ((c.r g) * ((c.r g)⁻¹ * c.i x)) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul, hg', one_mul]

lemma near_one : ∀ᶠ g in 𝓝 (1 : AbsGal F), piece (c.r g) = 1 := by
  have h' (a : Pieces G) : ∀ᶠ g in 𝓝 (1 : AbsGal F), piece (c.r g) = a → a = 1 := by
    by_cases ha : a = 1
    · exact .of_forall (fun _ _ => ha)
    filter_upwards [not_frequently.mp (mt (h.local_piece a) ha)] with g hg e using (hg e).elim
  filter_upwards [eventually_all.mpr h'] with g hg using hg _ rfl

end Canvas.Ready

namespace Canvas

open LAG

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
variable {G K : Type} [Group G] [Coord ℂ G] [Group K]
variable [RegularGroup ℂ G]
variable (c : Canvas F G K)

abbrev KZone (R : Subgroup (Pieces G)) := Zone (piece.comp c.i) R

def FieldFor (R : Subgroup (Pieces G)) (l : NFLevel F) :=
  l.emb.range = Zone (piece.comp c.r) R

variable [Affine ℂ G] {c} {R : Subgroup (Pieces G)} {l : NFLevel F}

def zone (e : c.FieldFor R l) : Canvas l.K (Zone piece R) (c.KZone R) where
  i := into piece c.i R
  w := c.w.codRestrict _ (fun z => by change piece (c.w z) ∈ R; rw [piece_w]; exact R.one_mem)
  N := c.N.comp (Zone piece R).subtype
  r := (c.r.comp l.emb.galMap.toMonoidHom).codRestrict _ (fun g => by
    have : l.emb.galMap g ∈ Zone (piece.comp c.r) R := by
      rw [← e]; exact ⟨_, rfl⟩
    exact this)

variable {ι : QpBar p ≃+* ℂ}
variable [NumberField F] [PeriodRings] [GeoAPI]

lemma Rich.zone {Y : FRep ℂ G} {b} (hy : c.Rich ι Y b) (e : c.FieldFor R l) :
    (Canvas.zone e).Rich ι (Y.comp (Zone piece R).subtype) b :=
  ⟨hy.alg.comp _ (regular_subgroup_subtype _), hy.deg,
    hy.geom.galRes l.emb, hy.wt.galRes hy.geom.finitelyRamified l.emb⟩

variable [TopologicalSpace G] [TopologicalSpace K]

lemma Ready.zone (h : c.Ready ι) (e : c.FieldFor R l) : (Canvas.zone e).Ready ι where
  w_central z g := Subtype.ext (h.w_central z g.val)
  i_ct := (h.i_ct.comp continuous_subtype_val).subtype_mk _
  r_dense := by
    refine range_zone h.r_dense R (fun g hg => ?_)
    have : g ∈ l.emb.range := by rw [e]; exact hg
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, rfl⟩
  dense := by
    refine range_zone h.dense R ?_
    rintro ⟨z, k⟩ (hk : piece (c.w z * c.i k) ∈ R)
    have : k ∈ c.KZone R := by rw [map_mul, piece_w, one_mul] at hk; exact hk
    exact ⟨(z, ⟨k, this⟩), rfl⟩
  N_reg := h.N_reg.comp (regular_subgroup_subtype _)
  N_w := h.N_w
  N_i x := h.N_i x.val
  cyclo n g := by
    change c.tate n (c.r (l.emb.galMap g)) = _
    rw [h.cyclo, cycloPow, cycloPowOver_galMap]
  sep := by
    obtain ⟨I, _, Y, b, hY, hsep⟩ := h.sep
    exact ⟨I, inferInstance, _, b, fun j => (hY j).zone e, fun x hx => Subtype.ext (hsep x.val hx)⟩

variable [CompatibleTopology ℂ G] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
variable [Joint.CompactGeneration]

lemma Ready.field (h : c.Ready ι) (R : Subgroup (Pieces G)) : ∃ l, c.FieldFor R l := by
  refine NFLevel.exists_level _ (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_)
  exact h.near_one.mono (fun g hg => show piece (c.r g) ∈ R by rw [hg]; exact R.one_mem)

omit [GeoAPI] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [Joint.CompactGeneration] in
lemma Ready.closed (h : c.Ready ι) (R : Subgroup (Pieces G)) : IsClosed (c.KZone R : Set K) :=
  ((piece_clopen (R : Set (Pieces G))).preimage h.i_ct).isClosed

lemma Ready.connected_conj (h : c.Ready ι)
    (x y : K) (g : G) (hg : piece g = 1) (eq : g * c.i x * g⁻¹ = c.i y) :
    ∃ a ∈ connectedComponent (1 : K), a*x*a⁻¹ = y := by
  refine (detect_conj _ _ h.closed ?_ x y g hg eq).imp (fun a ha => ⟨(h.component _).mp ha.1, ha.2⟩)
  intro R X hs hc
  obtain ⟨l, e⟩ := h.field R
  have : CompactSpace (c.KZone R) := isCompact_iff_compactSpace.mp (h.closed R).isCompact
  obtain ⟨_, Y, _, he⟩ := (h.zone e).lift hs hc
  exact ⟨Y, he.symm⟩
