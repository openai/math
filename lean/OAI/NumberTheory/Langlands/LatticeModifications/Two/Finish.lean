module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Projection
public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Sheets
public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Away
public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Recursion
import OAI.NumberTheory.Langlands.AG.CutExact
import OAI.NumberTheory.Langlands.AG.QC.DualIso
import OAI.NumberTheory.Langlands.HasRankLinearMap
import OAI.NumberTheory.Langlands.AG.StalkChart
import OAI.NumberTheory.Langlands.StalkSmooth
import OAI.RingTheory.Langlands.IsRegularLocalRing.Local
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.StalkBasic

/-!
# Projection between models and cut comparison
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}
    {X Y Z : Space k} {d : ℕ}

open QC Euler

namespace Cross

open RingTheory.Langlands

section

private def HomLine (L M : Line X) : Line X :=
  ⟨homObj L.bund M.sheaf, fun _ x => (L.isLine x).linearMap (M.isLine x)⟩

private lemma HomLine_cls (L M : Line X) :
    (HomLine L M).cls = -L.cls + M.cls :=
  Line.cls_eq (M := L.dual.mul M) (dualTensorIso L.bund M.sheaf).symm

private def sec {L M : Line X} (f : L.sheaf ⟶ M.sheaf) :
    (HomLine L M).sheaf.Sec where
  eval x := f.appL x
  naturality φ h :=
    (L.sheaf.isBC φ h).ext (fun _ =>
      ((L.sheaf.isBC φ h).mapHom_apply (M.sheaf.mapL φ h) _ _).trans
        (f.naturality ..).symm)

end


variable {z : Z ⟶ X}

lemma not_top (hc : ClosedImm z) (hd : ProperDim Z d) {m : ℕ} (hm : d < m)
    (p : X.Pt) (hp : iDim p = m) : p ∉ Set.range (ptMap z) := by
  rintro ⟨t,rfl⟩
  have hne : AG.dim Z ≠ ⊤ := (hd.dim_le.trans_lt (WithBot.coe_lt_coe.mpr (by simp))).ne
  have h : iDim t ≤ d := (dim_le_nat hne d).mp hd.dim_le (Set.mem_univ t)
  rw [← iDim_eq_of_dimCl (dimCl_of_closedEmbedding hc.pt t),hp] at h
  omega

variable [AmpleAPI]

private lemma regular (h : Model X (d+1))
    (hc : ClosedImm z) (hd : ProperDim Z d) (S : Line X) (s : S.sheaf.Sec)
    (zero : ∀ {A : CommAlgCat.{0} k} (x : X A), x ∈ Set.range z.app ↔ s.eval x = 0) :
    S.Regular s := by
  have := h.proper.ftSep
  have := pt_quasiSober X
  intro A _ x
  let p := point x (IsLocalRing.closedPoint A)
  obtain ⟨e⟩ := Line.Frame.nonempty S (stalkPoint p)
  refine ⟨_,_,_,e,map_stalkLift p x (point_le_closed x),?_⟩
  have := h.smooth.regular p
  have : IsDomain (stalk p) := IsRegularLocalRing.isDomain _
  apply IsRegular.of_ne_zero
  intro eq
  obtain ⟨t,et⟩ := (zero _).mpr (e.coeff_injective (by rw [eq,e.coeff_zero]))

  obtain ⟨u,hu,le⟩ := pt_exists_isMin p
  obtain ⟨r,rfl⟩ : u ∈ Set.range (point (stalkPoint p)) := by rwa [range_stalkPoint,Set.mem_Iic]
  exact not_top hc hd (Nat.lt_succ_self d) _ (iDim_of_dimCl (h.pure _ hu))
    ⟨point t r, by rw [ptMap_point,et]⟩

omit [AmpleAPI] in
lemma shifted (L : Line X) (a : R X) :
    deg X (Euler.e L.cls * a) = integrate L.sheaf a :=
  (integrate_e_mul ..).trans (integrate_iso (tensorLid _) _)

variable [HigherAPI] [ProperAPI] [GLengthExact k]

lemma cut (h : Model X (d+1)) (hc : ClosedImm z) (hd : ProperDim Z d)
    (L M : Line X) (f : L.sheaf ⟶ M.sheaf)
    (zero : ∀ {A : CommAlgCat.{0} k} (x : X A), x ∈ Set.range z.app ↔ f.appL x = 0)
    {a : R X} (ha : a ∈ I X ^ d) :
    deg X ((c M.cls - c L.cls) * a) = deg Z (bc z a) := by
  have := h.proper.ftSep
  have := hd.proper.ftSep
  let U := M.dual.mul (HomLine L M)
  let V := U.pull z
  have r := regular h hc hd (HomLine L M) (sec f) (fun x => zero x)
  have seq := r.cut hc (fun _ x => zero x) M.dual.isLine.isBundle.isFlat
  have fin : ((push z).obj V.sheaf).IsFinite := hc.finiteMap.proper.coherence (finite_line V) 0
  have eq : integrate U.sheaf a =
      integrate M.dual.sheaf a + integrate ((push z).obj V.sheaf) a :=
    integrate_rel h.proper seq (finite_line M.dual) (finite_line U) fin a
  have ex : c M.cls - c L.cls = Euler.e U.cls - Euler.e M.dual.cls := by
    have : U.cls = -L.cls := by simp [U,HomLine_cls]
    rw [c,c,this,Line.cls_dual]
    abel
  rw [ex,sub_mul,map_sub,shifted,shifted,eq,add_sub_cancel_left,
    push_integrate (HigherAPI.acyclicOver_affine hc.affine _), integrate_line hd V (bc_mem_pow z ha)]

end Cross

variable [Power k q] [AmpleAPI] [Grass.API]

namespace Fixed

lemma into_closed (a : X ⟶ Plane k n i) (r : Rational k q n i) :
    ClosedImm (into a r) :=
  ClosedImm.of_comp (g := (fixed q a).ι) (piece_closed a r)
    (closed a).finiteMap.proper.separated

variable [IsAlgClosed k]

lemma pd {a : X ⟶ Plane k n i} (h : Proper (toPt X))
    (hd : ∀ r : Rational k q n i, Model (piece a r).space d) :
    ProperDim (fixed q a).space d := by
  refine ⟨(closed a).finiteMap.proper.comp h, dim_le_iff.mpr (fun x => ?_)⟩
  obtain ⟨r,⟨t,rfl⟩,_⟩ := sheet a x
  rw [dimCl_of_closedEmbedding (into_closed a r).pt]
  exact (dimCl_le_dim _).trans (hd r).dim.le

end Fixed

variable [IsAlgClosed k] [HigherAPI] [ProperAPI] [GLengthExact k]

namespace Change
open Fixed

lemma Off.degree [SerreAPI] {f : Y ⟶ X} {a : X ⟶ Plane k n i} {m}
    (off : Off q f a)
    (h : Model X m) (g : Model Y m)
    (hd : ∀ r : Rational k q n i, Model (piece a r).space d) (lt : d < m)
    {b : R X} (hb : b ∈ I X ^ m) :
    deg Y (bc f b) = deg X b :=
  deg_iso_on h.pd g.pd (.of_comp g.projective h.proper.separated)
    (closed a).pt.isClosed_range.isOpen_compl
    (Cross.not_top (closed a) (pd h.proper hd) lt) (fun x => off.over x) hb


lemma localization (hi : i+1 < n) (b : Letter)
    (a : R (Graph k q n (i+1))) (ha : a ∈ I _ ^ (n-2)) :
    deg _ ((c (R' b).cls - c (L b).cls) * a) =
      ∑ᶠ r : Rational k q n (i+1), deg _ (bc (piece (gu (q := q)) r).ι a) := by
  have h : Model (Graph k q n (i+1)) (n-2+1) := by
    rw [show n-2+1 = n-1 by omega]; exact model_graph (by omega) hi
  have hd := pd h.proper (fun r => Sheets.model r hi)
  have : Finite (Rational k q n (i+1)) := finite_rational
  refine (Cross.cut h (closed gu) hd _ _ (compare b) ?_ ha).trans ?_
  · intro A x
    rw [zero]
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property, fun p => ⟨⟨x,p⟩,rfl⟩⟩
  refine (deg_parts hd (fun r => into_open gu r) (into_closed gu) (sheet gu)
    (bc_mem_pow _ ha)).trans (finsum_congr (fun r => ?_))
  rw [← bc_comp]
  rfl

variable [SerreAPI]

lemma minusDegree (hi : i+1 < n) (a : R (Minus k q n (i+1))) (h : a ∈ I _ ^ (n-1)) :
    deg _ (bc gm a) = deg _ a :=
  (Away.minusOff hi).degree (model_minus hi) (model_graph (by omega) hi)
    (fun r => (Sheets.lower r hi).overPt.model) (by omega) h


lemma plusDegree (hi : i+1 < n) (a : R (Plus k q n (i+1))) (h : a ∈ I _ ^ (n-1)) :
    deg _ (bc gp a) = deg _ a :=
  (Away.plusOff hi).degree (model_plus (by omega) hi.le) (model_graph (by omega) hi)
    (fun r => (Sheets.upper r).overPt.model) (by omega) h

end Change
end OAI.NumberTheory.Langlands.LatticeModifications.Two

end
end

/-!
# Summing the changes
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}
    {X : Space k} {u : ℕ}
open Euler Finset

lemma weight (hu : u < n) (x y : Pic X) :
    c x ^ u * c y ^ (n-1-u) ∈ I X ^ (n-1) := by
  have h := ((c_same x).pow u).mul ((c_same y).pow (n-1-u))
  rw [mul_one,mul_one,show u+(n-1-u) = n-1 by omega] at h
  exact h.left

variable [Power k q]

namespace Change

private def kind (u a : ℕ) : Letter := if a < u then .A else .B

variable (k q n i u)

private def w (j a : ℕ) : R (Graph k q n (i+1)) :=
  c (((if a < j then R' else L) (kind u a)).cls)

private def product (j : ℕ) :=
  ∏ a ∈ range (n-1), w k q n i u j a

private def rest (j : ℕ) :=
  ∏ a ∈ (range (n-1)).erase j, w k q n i u j a

variable {k q n i u}

private lemma mem (hj : j ∈ range (n-1)) :
    rest k q n i u j ∈ I _ ^ (n-2) := by
  rw [show n-2 = #((range (n-1)).erase j) by rw [card_erase_of_mem hj,card_range]; omega,
    ← prod_const]
  exact Ideal.prod_mem_prod (fun _ _ => c_mem _)


private lemma diff (hj : j ∈ range (n-1)) :
    product k q n i u (j+1) - product k q n i u j =
      (c (R' (kind u j)).cls - c (L (kind u j)).cls) * rest k q n i u j := by
  have e : (∏ a ∈ (range (n-1)).erase j, w k q n i u (j+1) a) = rest k q n i u j := by
    refine prod_congr rfl (fun a ha => ?_)
    have := (mem_erase.mp ha).1
    simp only [w, show a < j+1 ↔ a < j by omega]
  rw [product, ← mul_prod_erase _ _ hj,e,product, ← mul_prod_erase _ _ hj,
    w,ite_eq_left (Nat.lt_succ_self _),w,ite_eq_right (lt_irrefl _),sub_mul]
  rfl

private lemma split' (hu : u < n) {T : Type*} [CommMonoid T] (x y : T) :
    (∏ a ∈ range (n-1), if a < u then x else y) = x ^ u * y ^ (n-1-u) := by
  rw [split (range_mono (show u ≤ n-1 by omega)), card_range]

private lemma first (hu : u < n) :
    product k q n i u 0 = bc gm (c Am ^ u * c Bm ^ (n-1-u)) := by
  rw [map_mul,map_pow,map_pow,bc_c,bc_c,← split' hu]
  refine prod_congr rfl (fun a _ => ?_)
  rw [w,ite_eq_right (Nat.not_lt_zero a),kind]
  split <;> rfl


private lemma end_eq (hu : u < n) :
    product k q n i u (n-1) = bc gp (c Ap ^ u * c Bp ^ (n-1-u)) := by
  rw [map_mul,map_pow,map_pow,bc_c,bc_c,← split' hu]
  refine prod_congr rfl (fun a ha => ?_)
  rw [w,ite_eq_left (mem_range.mp ha),kind]
  split <;> rfl

end Change

variable [AmpleAPI] [Grass.API] [HigherAPI] [ProperAPI] [GLengthExact k]

lemma rotation_effect (hi : i < n) (hu : u < n) (r : Rotation k q n i) :
    (q : ℝ)^i * dplus k q n (i+1) u = (q : ℝ)^u * dminus k q n i u := by
  rw [dplus,Nat.add_sub_cancel, ← Nat.cast_pow,
      ← deg_flat (model_plus (Nat.succ_pos _) hi).pd r.finite r.rank (weight hu _ _),
      map_mul,map_pow,map_pow,bc_c,bc_c,r.pullA,r.pullB]
  have h := ((c_same_nsmul q Am).pow u).mul
    ((c_same (Bm : Pic (Minus k q n i))).pow (n-1-u))
  rw [mul_one,mul_one,show u+(n-1-u) = n-1 by omega] at h
  rw [h.deg_eq (model_minus hi).pd, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_pow,smul_mul_assoc,map_smul]
  rfl

variable [IsAlgClosed k] [SerreAPI]

namespace Change

lemma total (hi : i+1 < n) (hu : u < n) :
    dplus k q n (i+1) u - dminus k q n (i+1) u =
      ∑ j ∈ range (n-1), ∑ᶠ r, term k q n i u j r := by
  rw [dplus,Nat.add_sub_cancel,dminus,
    ← plusDegree hi _ (weight hu _ _),
    ← minusDegree hi _ (weight hu _ _),
    ← first hu, ← end_eq hu, ← map_sub, ← sum_range_sub, map_sum]
  refine sum_congr rfl (fun j hj => ?_)
  rw [diff hj, localization hi _ _ (mem hj)]
  rfl

end Change

variable [PBPushAPI]

lemma certificate (hi : i+1 < n) : Change.Certificate k q n i where
  model := model_graph (by omega) hi
  dense := Sheets.dense hi
  minusOff := Away.minusOff hi
  plusOff := Away.plusOff hi
  locus := Fixed.closed _
  zero x b := Change.zero b x
  pieceModel r := Sheets.model r hi
  minusDegree := Change.minusDegree hi
  plusDegree := Change.plusDegree hi
  localization := Change.localization hi
  total _ := Change.total hi
  value := Sheets.value hi


lemma difference (pos : 0 < i) (hi : i < n) (hu : u < n) :
    dplus k q n i u - dminus k q n i u = (-1)^(i-1) * (N k q n i : ℝ) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have g : Change.Certificate k q n i := certificate hi
  have : Finite (Rational k q n (i+1)) := Fixed.finite_rational
  have := Fintype.ofFinite (Rational k q n (i+1))
  have hj : i < n-1 := by omega
  rw [g.total u hu, sum_eq_single_of_mem i (mem_range.mpr hj)]
  · rw [finsum_eq_sum_of_fintype,mul_comm]
    simp [g.value u i hj,N,Nat.card_eq_fintype_card]
  · intro j hne ne
    simp [g.value u j (mem_range.mp hne),ne]

lemma finish (r : ∀ i, i < n → Rotation k q n i) : Result k q n := by
  have h : Numbers k q n :=
    { initial := Sheets.initial
      last := Sheets.last
      difference := difference
      rotate := fun hi hu => rotation_effect hi hu (r _ hi) }
  exact {
    main := {
      finite := fun _ => Fixed.finite_rational
      minus := model_minus
      plus := model_plus
      rotation := fun hi => r _ hi
      difference := h.difference
      coefficient := h.coefficient
    }
    all_indices := h
    change := fun _ => certificate
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Two
