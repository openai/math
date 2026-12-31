module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Atlas
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.Open
public import OAI.NumberTheory.Langlands.Layout.Supported
public import OAI.NumberTheory.Langlands.Defect
import OAI.NumberTheory.Langlands.Represent
import OAI.NumberTheory.Langlands.Split.SplitLength

/-!
# Joint layout for a coarse pair

Either side may use any small-defect layout supported by its full vertices.
Alignment of such layouts is automatic on either side. We retain exact caps on
the length of each edge block in the joint layout.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset

variable {C : Ac} [Abel C] {X : C} {ℓ : Length C ℝ}
  {ι κ : Type} {ε : ℝ}

/-- Layout supported on the given family, with small defect as supplied by balance. -/
structure Hosted (ℓ : Length C ℝ) (A : ι → Sb X) (L : Layout X ι) (ε : ℝ) : Prop where
  supported : L.Supported A
  defect : L.defect ℓ ≤ 14 * ε

theorem hosted_split {A : ι → Sb X} {S : Split X ι}
    (he : 0 ≤ ε) (h : ∀ i, S.block i ≤ A i) :
    Hosted ℓ A S.layout ε where
  supported i := by simpa using! h i
  defect := by simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 14) he

variable [Fintype ι] [Fintype κ]

namespace Balanced

variable {A : ι → Sb X} {m : ι → ℝ} {L L' : Layout X ι}

theorem exists_hosted (h : Balanced ℓ.sb A m ε) : ∃ L, Hosted ℓ A L ε := by
  obtain ⟨L, hL⟩ := h.exists_layout
  exact ⟨L, hL.supported, hL.defect⟩

theorem aligned (h : Balanced ℓ.sb A m ε)
    (hL : Hosted ℓ A L ε) (hL' : Hosted ℓ A L' ε) :
    L.Aligns ℓ L' (112 * ε) :=
  h.aligns hL.supported hL'.supported (by linarith only [hL.defect, hL'.defect])

end Balanced

omit [Fintype κ] in
theorem Hosted.map {A : ι → Sb X} {L : Layout X ι} (h : Hosted ℓ A L ε)
    (f : ι → κ) {B : κ → Sb X} (hle : ∀ i, A i ≤ B (f i)) :
    Hosted ℓ B (L.map f) ε :=
  ⟨h.supported.map f hle, h.defect⟩

/-- Conclusions for two layouts and a joint refinement. -/
structure Joint (ℓ : Length C ℝ) (L : Layout X ι) (M : Layout X κ)
    (N : Layout X (ι × κ)) (w : ι → κ → ℝ) (ε : ℝ) : Prop where
  defect : N.defect ℓ ≤ 14 * ε
  left : N.Refines ℓ L Prod.fst (112 * ε)
  right : N.Refines ℓ M Prod.snd (112 * ε)
  cap (i j) : ℓ.sb (N.split.block (i, j)) ≤ w i j

theorem Square.exists_joint {L : Layout X ι} {M : Layout X κ}
    {A B m n E w} (hs : Square ℓ.sb A m B n E w ε)
    (hL : Hosted ℓ A L ε) (hM : Hosted ℓ B M ε) :
    ∃ N, Joint ℓ L M N w ε := by
  obtain ⟨N, hN⟩ := hs.edges.exists_layout
  have hn : Hosted ℓ (Function.uncurry E) N ε := ⟨hN.supported, hN.defect⟩
  exact ⟨N, hN.defect,
    hs.left.aligned (hn.map Prod.fst (fun _ => hs.le_left ..)) hL,
    hs.right.aligned (hn.map Prod.snd (fun _ => hs.le_right ..)) hM,
    fun i j => (hN.block_le (i, j)).trans (hs.capped i j)⟩

variable {V G : Type} [Fintype V] {P : Route V G}
  {Q : Meshed G ι} {U : Meshed G κ}
  {L : Layout X Q.Vert} {M : Layout X U.Vert}

namespace Atlas.CoarseSquare

variable {a : Atlas G (Sb X)} (h : a.CoarseSquare P ℓ.sb Q U ε)
include h

theorem left : Balanced ℓ.sb (a.low Q) (Q.lowMass P.vol) ε := h.choose_spec.left

theorem right : Balanced ℓ.sb (a.high U) (U.highMass P.vol) ε := h.choose_spec.right

theorem joint (hL : Hosted ℓ (a.low Q) L ε) (hM : Hosted ℓ (a.high U) M ε) :
    ∃ N, Joint ℓ L M N (P.overlapWeight Q U) ε :=
  h.choose_spec.exists_joint hL hM

end Atlas.CoarseSquare

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-!
# Cost packing for high partners

If a low mesh takes part in many squares with equal-width (horiz)
pairwise disjoint high sides, the joint layouts have a sharp *sum*
bound for exceptional lengths across all squares. This is the
calculation for densities in the pole argument. No coincidence of
the low block layout is needed for the bound.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

open Finset

variable {V L I ι κ : Type}
    {P : Route V L} {Q : Meshed L ι} {R : Meshed L κ}

/-- Cost estimate for edges supported over a place subset. -/
def fee [Fintype ι] [Fintype κ]
    (P : Route V L) (Q : Meshed L ι) (R : Meshed L κ) (s : Finset V) : ℝ :=
  ∑ v ∈ s, ∑ z, ∑ h, P.overlapPortion Q R z h v

lemma joint_fee {C : Ac} [Abel C] {X : C} {ℓ : Length C ℝ}
    [Finite L] [Fintype V] [Fintype ι] [Fintype κ]
    {A : Layout X Q.Vert} {B : Layout X R.Vert} {ε} {N}
    (hj : Joint ℓ A B N (P.overlapWeight Q R) ε) (ho : P.Open Q R)
    {t : Set (Q.Vert × R.Vert)} {s : Finset V}
    (hs : ∀ z h, (z,h) ∈ t → ∀ v, P.Overlap Q R z h v → v ∈ s) :
    ℓ.sb (N.split.part t) ≤ P.fee Q R s := by
  classical
  rw [show t = ↑(univ.filter (· ∈ t)) by ext; simp, Split.len_part_finset,
    sum_filter, Fintype.sum_prod_type, fee]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun z _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun h _ ↦ ?_
  split_ifs with ht
  · refine (hj.cap z h).trans ?_
    exact le_of_eq (sum_subset (subset_univ s) (fun v _ hv ↦
      overlapPortion_zero fun e ↦ hv (hs z h ht v e))).symm
  · exact sum_nonneg (fun v _ ↦ ho.overlapPortion_nonneg z h v)

variable [Fintype κ] [Fintype I] [Finite L] {U : I → Meshed L κ}

private lemma pack_one (h : ∀ i, P.Open Q (U i))
    (hd : ∀ i j, (U i).I.Hit (U j).I → ∀ l ∈ (U i).S, l ∈ (U j).S → i = j)
    (k : I) (hw : ∀ i, (U i).horiz = (U k).horiz)
    {v} (hv : v ∈ P.active) (z : Q.Vert) :
    ∑ i, ∑ f, P.overlapPortion Q (U i) z f v ≤
      Q.lowMass P.vol z * P.lowShare Q.toSide (U k).toSide v := by
  classical
  let Z := Σ i, (U i).Vert
  let T := univ.filter fun e : Z ↦ P.Overlap Q (U e.1) z e.2 v
  have ha {e} (he : e ∈ T) := (mem_filter.mp he).2
  have hsum := Seg.sum_increments Real.exp_monotone ((h k).low.seg_pos z)
    T (fun e ↦ P.zone Q (U e.1) z e.2 v)
    (fun _ he ↦ (ha he).pos)
    (fun _ _ ↦ Seg.inter_le_left)
    (by
      rintro ⟨i,a⟩ ea ⟨j,b⟩ eb ⟨_, hi, hj⟩
      have ai := (mem_zone.mp hi).2
      have bj := (mem_zone.mp hj).2
      have e : (U i).label a = (U j).label b :=
        (ha ea).label.symm.trans (ha eb).label
      have ei := Seg.mem_mono ((h i).high.seg_le _) ai
      have ej := Seg.mem_mono ((h j).high.seg_le _) bj
      obtain rfl := hd i j ⟨_,ei,ej⟩ _ (show (U i).label a ∈ _ from a.2.2)
        (by rw [e]; exact b.2.2)
      have eq : a = b := (h i).high.unique ⟨_,ai,bj⟩ e
      subst b
      rfl)
  have eq : (Q.seg z).cost * P.rate Q.toSide (U k).toSide v =
      Q.lowMass P.vol z * P.lowShare Q.toSide (U k).toSide v := by
    rw [Meshed.lowMass, rate]
    ring
  rw [← eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum.1 ((h k).rate_pos hv).le)
  rw [← Fintype.sum_sigma', sum_mul, ← sum_subset (subset_univ T)]
  · refine sum_le_sum fun e he ↦ le_of_eq ((ha he).portion_rate.trans ?_)
    have er : P.rate Q.toSide (U e.1).toSide v = P.rate Q.toSide (U k).toSide v := by
      simp only [rate, lowShare, factor, Side.highOrd, hw e.1]
    rw [er]
    rfl
  · exact fun e _ he ↦ overlapPortion_zero fun b ↦ he (mem_filter.mpr ⟨mem_univ _, b⟩)

lemma pack [Fintype ι] (h : ∀ i, P.Open Q (U i))
    (hd : ∀ i j, (U i).I.Hit (U j).I → ∀ l ∈ (U i).S, l ∈ (U j).S → i = j)
    (k : I) (hw : ∀ i, (U i).horiz = (U k).horiz)
    {s : Finset V} (hs : ∀ v ∈ s, v ∈ P.active) :
    ∑ i, P.fee Q (U i) s ≤ P.vol * ∑ v ∈ s, P.lowShare Q.toSide (U k).toSide v := by
  unfold fee
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v hv ↦ ?_
  rw [sum_comm, ← (h k).low.sum_lowMass P.vol, sum_mul]
  exact sum_le_sum fun z _ ↦ pack_one h hd k hw (hs v hv) z

lemma fee_le [Fintype ι] (h : P.Open Q R)
    {s : Finset V} (hs : ∀ v ∈ s, v ∈ P.active) :
    P.fee Q R s ≤ P.vol * ∑ v ∈ s, P.lowShare Q.toSide R.toSide v := by
  simpa using pack (U := fun _ : Unit ↦ R) (fun _ ↦ h)
    (fun _ _ _ _ _ _ ↦ Subsingleton.elim ..) () (fun _ ↦ rfl) hs

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route
