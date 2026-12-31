module
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.Translate
public import OAI.NumberTheory.Langlands.LatticeModifications.MassSpace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Degree sector of a marked chain

Sector = determinant degree at the endpoint. Tracking this discrete invariant
lets us use a finite independent coloring of plaques even though colorability
is restricted to the pitch-zero subgroup.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
open _root_.OAI.NumberTheory.Langlands.Witt AG Space _root_.CategoryTheory Finset

variable (G : Ground) {w : List (Step G.n G.E)}
  {A : CommAlgCat.{0} G.k}

local notation "M" w:max => marked G.p G.k G.σ w
local notation "L" => latSpace G.p G.k G.n G.E
local notation "m" => lat.mass G.p G.k G.n

@[expose] public def indexLat (x : (L).Pt) : ℤ :=
  ∑ e, -m (ptMap (pi.π _ e) x)

@[expose] public def indexEnd (x : (M w).Pt) : ℤ :=
  G.indexLat (ptMap (marked.forget .. ≫ chain.tgt ..) x)

public lemma indexLat_point (x : L A) (t) :
    G.indexLat (point x t) = ∑ e, -m (point (x e) t) := by
  simp only [indexLat, ptMap_point]
  rfl

public lemma indexEnd_point (x : (M w) A) (t) :
    G.indexEnd (point x t) = G.indexLat (point x.val.tgt t) := by
  rw [indexEnd, ptMap_point]
  rfl

section field

variable {K : Type} [Field K] [Algebra G.k K] [ZeroCast K G.p] [PerfectRing K G.p]
local notation "B" => CommAlgCat.of G.k K

lemma translate (x : L B) (j : G.J) :
    G.indexLat (point ((latSpace.translate j).app x) ⊥) =
      G.indexLat (point x ⊥) + G.pitch j := by
  rw [indexLat_point, indexLat_point, pitch, finsum_eq_sum_of_fintype, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  change -m (point ((lat.translate j e).app (x e)) ⊥) = _
  rw [← lat.pt_lattice (x e), lat.translate_pt, lat.mass_field, lat.mass_field, Lat.mass_gauge,
    neg_add_rev]
  congr 1
  apply WithTop.coe_injective
  rw [← Residual.ord_det]
  refine (Lat.mass_rat (J.gauge (j.map (algebraMap G.k K)) e)).symm.trans ?_
  rw [J.gauge_map]
  change Laurent.ord (((Laurent.map _).mapMatrix _).det) = _
  rw [← RingHom.map_det, Laurent.ord_map (algebraMap G.k K).injective]
  rfl

lemma down {r} {x y : lat G.p G.k G.n B} (h : lat.Down r x y) :
    m (point x ⊥) - m (point y ⊥) = r := by
  rw [← lat.pt_lattice x, ← lat.pt_lattice y] at *
  rw [lat.mass_field, lat.mass_field]
  exact (Lat.pt_down.mp h).mass

lemma edge {s : Step G.n G.E} {x y : L B} (h : latSpace.Edge s x y) :
    G.indexLat (point x ⊥) = G.indexLat (point y ⊥) + s.charge := by
  rw [← sub_eq_iff_eq_add', indexLat_point, indexLat_point, ← sum_sub_distrib,
    sum_eq_single s.factor]
  · cases hd : s.down
    · simp only [Step.charge, hd, Bool.false_eq_true, ↓reduceIte]
      linarith [down G (h.up hd)]
    · simp only [Step.charge, hd, ↓reduceIte]
      linarith [down G (h.down hd)]
  · intro e _ ne
    rw [h.inactive e ne, sub_self]
  · simp

end field

public lemma indexEnd_translate (x : (M w).Pt) (j : G.J) :
    G.indexEnd (ptMap (marked.translate j w) x) = G.indexEnd x + G.pitch j := by
  obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect G.p x
  rw [ptMap_point,indexEnd_point,indexEnd_point]
  exact translate G x.val.tgt j

public lemma indexEnd_rotate {s : Step G.n G.E} (x : (M (w ++ [s])).Pt) :
    G.indexEnd (ptMap (marked.rotate G.p G.k G.σ w [s]) x) = G.indexEnd x + s.charge := by
  obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect G.p x
  rw [ptMap_point,indexEnd_point,indexEnd_point]
  exact edge G x.val.right.edge_single

public lemma continuous_indexEnd :
    Continuous (G.indexEnd (w := w)) := by
  unfold indexEnd indexLat
  refine continuous_finsetSum _ fun e _ ↦ Continuous.neg ?_
  let f : M w ⟶ lat G.p G.k G.n :=
    (marked.forget .. ≫ chain.tgt ..) ≫ pi.π _ e
  let g : M w ⟶ lat G.p G.k G.n :=
    { app := fun _ ↦ lat.std _ _ _
      naturality := fun φ _ ↦ (lat.map_std φ).symm }
  have hc : lat.Close f g := fun _ _ x ↦ (marked.isMarked x).finite.apply e
  have hb : Continuous (fun x ↦ m (ptMap g x)) := by
    refine (continuous_const (y := (0 : ℤ))).congr fun x ↦ ?_
    obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect G.p x
    rw [ptMap_point]
    change 0 = m (point (lat.std ..) ⊥)
    rw [← Lat.pt_std, lat.mass_field, Lat.mass_std]
  refine (hc.mass_lc.continuous.add hb).congr fun x ↦ ?_
  simp only [Pi.add_apply, sub_add_cancel]
  obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect G.p x
  simp only [ptMap_point]
  rfl

public def band (a : ℕ) : Finset ℤ :=
  let n : ℤ := Fintype.card G.E * (a * G.n)
  Finset.Icc (-n) n

public lemma indexLat_band
    {K : Type} [Field K] [Algebra G.k K] [ZeroCast K G.p] [PerfectRing K G.p]
    {a : ℕ} {x : L (CommAlgCat.of G.k K)}
    (h : Within a x (latSpace.std _ _ _ _)) :
    G.indexLat (point x ⊥) ∈ G.band a := by
  rw [indexLat_point, band, mem_Icc, ← abs_le]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_neg]
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e _ ↦ ?_
  have w : Within a (x e) (lat.std ..) := h.apply e
  rw [← Lat.pt_std] at w
  rw [← lat.pt_lattice (x e)] at w ⊢
  rw [lat.mass_field]
  have w := Lat.pt_within.mp w
  have h₁ := Lat.mass_mono w.forward
  have h₂ := Lat.mass_mono w.backward
  rw [Lat.mass_shrink, Lat.mass_std] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

public lemma band_zero : G.band 0 = {0} := by simp [band]

public lemma pitch_band {a : ℕ} {j : G.J} (hj : (J.gauge j).Bounded a) : G.pitch j ∈ G.band a := by
  let x : L (CommAlgCat.of G.k G.k) := latSpace.std _ _ _ _
  have h0 : G.indexLat (point x ⊥) = 0 := by
    rw [G.indexLat_point]
    apply sum_eq_zero
    intro e _
    change -m (point (lat.std ..) ⊥) = 0
    rw [← Lat.pt_std, lat.mass_field, Lat.mass_std, neg_zero]
  have h := translate G x j
  rw [h0,zero_add] at h
  rw [← h]
  apply G.indexLat_band
  exact latSpace.within_translate _ _ hj

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
