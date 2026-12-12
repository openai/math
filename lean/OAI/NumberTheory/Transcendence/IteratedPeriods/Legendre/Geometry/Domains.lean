module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Charts
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Curves.Punctured

/-!
# Exact domains for Legendre charts

We extend the germ dictionary to arbitrary connected or disconnected
opens with markings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry

open OAI.NumberTheory.Transcendence.IteratedPeriods Set Filter Topology

@[expose] public section

def coords : Fin 2 → R := ![t, ↑(unit.unit⁻¹)]

abbrev encode (x : line.domain) := line.evaluate x ∘ coords

/-- Its domain and comparisons are exactly this marked chart. -/
def Represents (e : Frame) (B : ComparisonBranch) {U} (p : Patch U) : Prop :=
    B.chart.dom = Set.range (encode ∘ p.inc) ∧
    ∀ x : U, B.chart.comparison (encode (p.inc x)) = (F.comparison e (p.b x)).val

structure ExactFrame (e : Frame) : Prop where
  toBranch {U} (p : Patch U) : ∃ B, Represents e B p
  toPatch (B : ComparisonBranch) : ∃ U, ∃ p : Patch U, Represents e B p
  conn (B : ComparisonBranch) (x : line.domain) :
    B.chart.connectionMatrix (encode x) = ![(F.connection e ()).map (line.evaluate x), 0]

lemma encode_eq (x : line.domain) : encode x = parameterCoordinates (x.val ()) := by
  have h := congrArg (line.evaluate x) unit.mul_val_inv
  rw [map_mul, map_mul, map_sub, line.evaluate_coordinate, map_one] at h
  funext i
  fin_cases i
  · exact line.evaluate_coordinate _ _
  · exact (inv_eq_of_mul_eq_one_right h).symm

lemma encode_first (x : line.domain) : encode x 0 = x.val () := line.evaluate_coordinate _ _

lemma encode_embedding : IsEmbedding encode := by
  let f : (Fin 2 → ℂ) → Unit → ℂ := fun v _ => v 0
  refine IsEmbedding.of_comp (g := f) (continuous_pi (fun i => line.continuous_evaluate _)) (by fun_prop) ?_
  have h : f ∘ encode = Subtype.val := funext fun x => funext fun _ => encode_first x
  rw [h]
  exact IsEmbedding.subtypeVal

open MvPolynomial
lemma coords_generate : Algebra.adjoin ℚ (range coords) = ⊤ := by
  let S := Algebra.adjoin ℚ (range coords)
  apply top_unique
  intro z _
  have h (i) : coords i ∈ S := Algebra.subset_adjoin ⟨_,rfl⟩
  have e : algebraMap _ R line.poly = t*(t-1) := by
    change algebraMap _ R (X () * (X () - 1)) = _
    rw [map_mul, map_sub, map_one]; rfl
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj line.poly z
  rw [show z = algebraMap _ R p * coords 1 ^ n by
    rw [← hp, mul_assoc, ← mul_pow, e, show t * (t-1) * coords 1 = 1 from unit.mul_val_inv,
      one_pow, mul_one]]
  refine S.mul_mem ?_ (S.pow_mem (h _) _)
  clear hp
  induction p using MvPolynomial.induction_on with
  | C q => exact IsScalarTower.algebraMap_apply ℚ (MvPolynomial Unit ℚ) R q ▸ S.algebraMap_mem q
  | add _ _ a b => rw [map_add]; exact S.add_mem a b
  | mul_X _ _ a => rw [map_mul]; exact S.mul_mem a (h 0)

end

lemma mark_unique (hc : CalibratedFamily F) (e : Frame) (x : line.domain) {b b' : F.Mark (Fin 2) x}
    (h : (F.comparison e b).val = (F.comparison e b').val) : b = b' := by
  ext i
  apply F.cell.castB_injective _ _ ℚ ℂ
  exact (((hc.well _).displays e b _).mpr rfl i).trans
    (((hc.well _).displays e b' _).mpr (Units.ext h) i).symm

/-- Propagate a basis assignment locally agreeing with patches. -/
lemma glue (U) (ho : IsOpen U) (hs : U ⊆ line.domain)
    (b : (x : U) → F.Mark (Fin 2) (CohomologyFamily.incl hs x))
    (hl : ∀ x, ∃ V, ∃ p : Patch V,
      ∀ᶠ y in 𝓝 x, ∃ hv : y.val ∈ V, b y = p.b ⟨y.val,hv⟩) :
    ∃ p : Patch U, ∀ x, p.b x = b x := by
  refine ⟨⟨ho, hs, ⟨b,?_⟩⟩, fun _ => rfl⟩
  apply Curves.path_induction (fun x y q => F.transportFrame (q.map (CohomologyFamily.incl hs)) (b x) = b y)
  · intro x y z γ δ h k
    rw [Curves.πpath.map_trans, F.transportFrame_trans, h, k]
  intro x
  obtain ⟨V,p,h⟩ := hl x
  refine ⟨_,h,fun y z q hq => ?_⟩
  obtain ⟨hy,ey⟩ := hq ⟨_,q.source⟩
  obtain ⟨hz,ez⟩ := hq ⟨_,q.target⟩
  let q' : Path (⟨y.val,hy⟩ : V) ⟨z.val,hz⟩ :=
    ⟨⟨fun t => ⟨(q t).val, (hq ⟨t,rfl⟩).choose⟩, by fun_prop⟩,
      Subtype.ext (congrArg (fun x : U => x.val) q.source),
      Subtype.ext (congrArg (fun x : U => x.val) q.target)⟩
  rw [ey,ez]
  exact p.travels (.mk q')

local notation "proj" => fun x : Unit → ℂ => x ()

lemma represents_of {e : Frame} {U} {p : Patch U} {B : ComparisonBranch}
    (hd : B.dom = place ⁻¹' U)
    (he : ∀ x : U, B.comparisonMatrix (proj x.val) = (F.comparison e (p.b x)).val) :
    Represents e B p := by
  refine ⟨?_, fun x => ?_⟩
  · change parameterCoordinates '' _ = _
    rw [hd]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨place z,hz⟩, encode_eq _⟩
    rintro ⟨x,rfl⟩
    exact ⟨proj x.val,x.property,(encode_eq (p.inc x)).symm⟩
  rw [encode_eq]
  exact he x

lemma familyC_proj (e : Frame) {U} (p : Patch U) (x : U) :
    familyC e p (proj x.val) = (F.comparison e (p.b x)).val :=
  congrArg Units.val (p.comparisonFamily_comparison e x)

lemma exactFrame {e : Frame} (hc : CalibratedFamily F) (hm : ChartModel e) : ExactFrame e where
  toBranch p := by
    obtain ⟨B,hd,he⟩ := hm.branch p
    exact ⟨B, represents_of hd fun x => by rw [he, familyC_proj]⟩
  toPatch B := by
    let U := proj ⁻¹' B.dom
    have ho : IsOpen U := B.isOpen.preimage (continuous_apply _)
    have hs : U ⊆ line.domain := fun x hx => (good (proj x)).mpr (B.good hx)
    have loc (x : U) : ∃ V, ∃ p : Patch V, ∀ᶠ y in 𝓝 x, ∃ hy : y.val ∈ V,
        B.comparisonMatrix (proj y.val) = (F.comparison e (p.b ⟨y.val,hy⟩)).val := by
      obtain ⟨V,hx,p,h⟩ := hm.germs B (proj x.val) x.property
      refine ⟨V,p,?_⟩
      filter_upwards [(continuous_subtype_val.continuousAt (x := x)).eventually (p.isOpen.eventually_mem hx),
        (((continuous_apply ()).comp continuous_subtype_val).continuousAt (x := x)).eventually h]
        with y hy he
      exact ⟨hy,he.trans (familyC_proj e p ⟨y.val,hy⟩)⟩
    have val (x : U) : ∃ b : F.Mark (Fin 2) (CohomologyFamily.incl hs x),
        B.comparisonMatrix (proj x.val) = (F.comparison e b).val := by
      obtain ⟨V,p,h⟩ := loc x
      obtain ⟨hx,he⟩ := h.self_of_nhds
      exact ⟨p.b ⟨_,hx⟩,he⟩
    choose b hb using val
    obtain ⟨p,hp⟩ := glue U ho hs b fun x => by
      obtain ⟨V,p,h⟩ := loc x
      refine ⟨V,p,h.mono fun y hy => ?_⟩
      obtain ⟨hy,he⟩ := hy
      exact ⟨hy, mark_unique hc e (CohomologyFamily.incl hs y) (b := b y) (b' := p.b ⟨_,hy⟩) ((hb y).symm.trans he)⟩
    exact ⟨U,p,represents_of (p := p) rfl fun x => by rw [hp]; exact hb x⟩
  conn B x := by
    rw [encode_eq]
    funext i
    fin_cases i
    · exact hm.connection x
    · change (0 : Matrix _ _ _).map _ = 0
      ext; simp

public theorem CalibrationDictionary.exactFrame (hc : CalibrationDictionary) :
    ∃ e, ExactFrame e :=
  hc.frame.imp fun _ hm => Geometry.exactFrame hc.cal hm

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry
