module

public import OAI.NumberTheory.Langlands.FRep.Algebraic
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.FRep.WeightsBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Lift
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-! Weight-homogeneous lifting argument in a generality working also over
the component fields. As for Z : joint, adapted here to the setup lem : g-compact. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

open LAG

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
variable {G K : Type} [Group G] [Coord ℂ G] [Group K]

structure Canvas (F : Type) [Field F] (G K : Type) [Group G] [Group K] where
  w : ℂˣ →* G
  i : K →* G
  r : AbsGal F →* G
  N : G →* ℂˣ

namespace Canvas

variable (c : Canvas F G K) (ι : QpBar p ≃+* ℂ)

def whirl (x : ℂˣ × K) : G := c.w x.1 * c.i x.2

def Degree (Y : FRep ℂ G) (b : ℤ) :=
  ∀ z, Y.ρ (c.w z) = (z ^ b).val • (1 : Module.End ℂ Y)

def source (Y : FRep ℂ G) : FRep (QpBar p) (AbsGal F) :=
  (Y.comp c.r).map ι.symm.toRingHom

def tate (n : ℤ) : G →* ℂ :=
  Units.coeHom ℂ |>.comp ((zpowGroupHom n).comp c.N)

section

variable [NumberField F] [PeriodRings]

structure Rich (Y : FRep ℂ G) (b : ℤ) : Prop where
  alg : Y.Algebraic
  deg : c.Degree Y b
  geom : (c.source ι Y).Geometric
  wt : (c.source ι Y).HasWeight ι (-b)

variable [TopologicalSpace G] [TopologicalSpace K]

structure Ready : Prop where
  w_central : ∀ z g, Commute (c.w z) g
  i_ct : Continuous c.i
  r_dense : ZDense ℂ (Set.range c.r)
  dense : ZDense ℂ (Set.range c.whirl)
  N_reg : Regular ℂ c.N
  N_w : ∀ z, c.N (c.w z) = z ^ 2
  N_i : ∀ x, c.N (c.i x) = 1
  cyclo : ∀ n g, c.tate n (c.r g) = ι (cycloPow F p n g)
  sep : ∃ (I : Type) (_ : Finite I) (Y : I → FRep ℂ G) (b : I → ℤ),
    (∀ j, c.Rich ι (Y j) (b j)) ∧ (∀ x, (∀ j, (Y j).ρ (c.i x) = 1) → x = 1)

end

section

variable {c} {Y Z : FRep ℂ G} {b d : ℤ}
omit [Coord ℂ G]

lemma Degree.tensor (hy : c.Degree Y b) (hz : c.Degree Z d) :
    c.Degree (Y.tensor Z) (b+d) := by
  intro t
  rw [FRep.ρ_tensor, hy, hz, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    TensorProduct.map_one, smul_smul, zpow_add, Units.val_mul]

lemma Degree.dual (hy : c.Degree Y b) : c.Degree Y.dual (-b) := by
  intro t
  rw [FRep.ρ_dual, ← map_inv, hy, inv_zpow, zpow_neg, map_smul]
  rfl

lemma Degree.sub (hy : c.Degree Y b) (S : Y.Subrep) : c.Degree (Y.sub S) b :=
  fun z => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hy z) x.val)

lemma source_iso (Y : FRep ℂ G) : ((c.source ι Y).map ι.toRingHom).Iso (Y.comp c.r) := by
  refine (FRep.map_map ..).trans ?_
  rw [show ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ from RingHom.ext ι.apply_symm_apply]
  exact FRep.map_id _

end

variable [NumberField F] [PeriodRings] {c ι}
variable {Y Z : FRep ℂ G} {b d : ℤ}

section

variable [GeoAPI]

lemma Rich.one : c.Rich ι 1 0 := by
  have e : (c.source ι 1).Iso 1 := FRep.map_one_iso _
  refine ⟨FRep.algebraic_one, fun z => ?_, e.geometric_iff.mpr FRep.geometric_one,
    e.hasWeight_iff.mpr (by simpa using FRep.hasWeight_one)⟩
  rw [zpow_zero, Units.val_one, one_smul]
  rfl

lemma Rich.tensor (hy : c.Rich ι Y b) (hz : c.Rich ι Z d) :
    c.Rich ι (Y.tensor Z) (b+d) := by
  have e : (c.source ι (Y.tensor Z)).Iso ((c.source ι Y).tensor (c.source ι Z)) := by
    rw [source, FRep.comp_tensor]
    exact FRep.map_tensor_iso ..
  exact ⟨hy.alg.tensor hz.alg, hy.deg.tensor hz.deg, e.geometric_iff.mpr (hy.geom.tensor hz.geom),
    e.hasWeight_iff.mpr (neg_add b d ▸ hy.wt.tensor hz.wt)⟩

lemma Rich.dual [RegularGroup ℂ G] (hy : c.Rich ι Y b) :
    c.Rich ι Y.dual (-b) := by
  have e : (c.source ι Y.dual).Iso (c.source ι Y).dual := by
    rw [source, FRep.comp_dual]
    exact FRep.map_dual_iso ..
  exact ⟨hy.alg.dual, hy.deg.dual, e.geometric_iff.mpr hy.geom.dual,
    e.hasWeight_iff.mpr hy.wt.dual⟩

lemma Rich.sub (hy : c.Rich ι Y b) (S : Y.Subrep) :
    c.Rich ι (Y.sub S) b := by
  have e : (c.source ι (Y.sub S)).Embeds (c.source ι Y) :=
    ((Y.embeds_sub S).comp _).map _
  exact ⟨hy.alg.sub _, hy.deg.sub _, hy.geom.of_embeds e, hy.wt.of_embeds e⟩

end

namespace Ready

open WeightMonodromy

variable [TopologicalSpace G] [TopologicalSpace K]
variable (h : c.Ready ι)
include h

lemma twist_i (Y : FRep ℂ G) (n : ℤ) :
    (Y.twist (c.tate n)).comp c.i = Y.comp c.i := by
  rw [FRep.comp_twist, show (c.tate n).comp c.i = 1 from MonoidHom.ext (fun x => by
    change ((c.N (c.i x))^n).val = 1
    simp [h.N_i]), FRep.twist_one]

lemma twist [GeoAPI] (hy : c.Rich ι Y b) (n : ℤ) :
    c.Rich ι (Y.twist (c.tate n)) (b + 2 * n) := by
  have e : (c.source ι (Y.twist (c.tate n))).Iso ((c.source ι Y).tate n) := by
    rw [source, FRep.comp_twist]
    refine (FRep.map_twist_iso ..).trans ?_
    have : ι.symm.toRingHom.toMonoidHom.comp ((c.tate n).comp c.r) = cycloPow F p n :=
      MonoidHom.ext fun x => by
        change ι.symm (c.tate n (c.r x)) = _
        rw [h.cyclo, ι.symm_apply_apply]
    rw [this]
    exact FRep.Iso.refl _
  refine ⟨hy.alg.twist _ ?_, ?_, e.geometric_iff.mpr (hy.geom.tate _),
    e.hasWeight_iff.mpr (by rw [neg_add]; exact hy.wt.tate _)⟩
  · exact ((Joint.regular_zpow n).comp h.N_reg).units_val
  intro t
  rw [FRep.ρ_twist, hy.deg, smul_smul]
  change _ • (1 : Module.End ℂ Y) = _ • (1 : Module.End ℂ Y)
  congr 1
  change ((c.N _)^n).val * _ = _
  rw [h.N_w, zpow_add, zpow_mul, Units.val_mul, mul_comm]; rfl

lemma stable (hy : c.Rich ι Y b) : Function.Surjective (Y.compSub c.i) := by
  let S := Submodule.span ℂ (Set.range (Y.ρ ∘ c.i))
  apply FRep.compSub_surjective_of_span
  intro g
  refine zClosure_minimal ?_ ((zClosed_submodule ℂ S).preimage hy.alg.regular) (h.dense.mem_zClosure g)
  rintro _ ⟨⟨z, k⟩, rfl⟩
  change Y.ρ (c.w z * c.i k) ∈ S
  rw [map_mul, hy.deg, smul_mul_assoc, one_mul]
  exact S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)

lemma simple (hy : c.Rich ι Y b) :
    (Y.comp c.i).Simple ↔ (c.source ι Y).Simple := by
  rw [Y.simple_comp_iff_of_sub (h.stable hy), ← hy.alg.simple_comp_iff h.r_dense,
    source, FRep.simple_map_iff]

variable [GeoAPI] [RegularGroup ℂ G] [CompatibleTopology ℂ G]
variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
variable [Joint.CompactGeneration]

lemma lift {X : FRep ℂ K} (hs : X.Simple) (hc : X.IsContinuous) :
    ∃ b Y, c.Rich ι Y b ∧ X.Iso (Y.comp c.i) := by
  obtain ⟨I, _, Y, b, hY, hsep⟩ := h.sep
  refine Joint.CompactGeneration.simple (fun X => ∃ d Z, c.Rich ι Z d ∧ X.Iso (Z.comp c.i))
    ⟨_, _, .one, FRep.Iso.refl _⟩ ?_ ?_ ?_ (fun j => (Y j).comp c.i)
    (fun j => ⟨_, _, hY j, FRep.Iso.refl _⟩) (fun j => (hY j).alg.continuous.comp _ h.i_ct)
    hsep X hc hs
  · rintro _ _ ⟨_, _, hZ, e⟩ ⟨_, _, hZ', e'⟩
    exact ⟨_, _, hZ.tensor hZ', by rw [FRep.comp_tensor]; exact e.tensor e'⟩
  · rintro _ ⟨_, _, hZ, e⟩
    exact ⟨_, _, hZ.dual, by rw [FRep.comp_dual]; exact e.dual⟩
  · rintro _ _ ⟨_, _, hZ, e⟩ he
    obtain ⟨S, he⟩ := (he.trans e.embeds).exists_sub
    obtain ⟨S, rfl⟩ := h.stable hZ S
    exact ⟨_, _, hZ.sub S, by rw [FRep.comp_sub]; exact he⟩
