module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Center

/-!
# Reversing an exchange square

To get dye corrections on both legs, always oriented old leg → new leg,
use Paint once forward and once after reversing each path. Not to be
confused with `Square.swap`, which swaps old and new. In particular both
legs use **the same chart parameters** u,v: see `Chart.twirl`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)
open Step

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] {x y : Step n E}
  {γ α : R}

def Square.twirl (d : Square n E R) : Square n E R :=
  ⟨d.g⁻¹,d.c⁻¹,d.b⁻¹,d.a⁻¹⟩

lemma Square.map_twirl (d : Square n E R) (f : R →+* S) :
    d.twirl.map f = (d.map f).twirl := by simp [twirl,map]

lemma Square.twirl_K (d : Square n E R) (y : Step n E) (α) :
    d.twirl.K y.rev α = d.swap.T' y α := by simp [twirl,K,swap,T']

lemma Square.twirl_T (d : Square n E R) (y : Step n E) (α) :
    d.twirl.T y.rev α = d.swap.K' y α := rfl

lemma Square.Valid.twirl {d : Square n E R} (h : d.Valid x y γ α)
    (hg : IsRegular γ) (ha : IsRegular α) :
    d.twirl.Valid y.rev x.rev α γ := by
  rw [Square.valid_iff,d.twirl_K,d.twirl_T]
  exact (h.swap.across' ha hg).2.symm

def twirlEdge (P : x.Edge γ) : x.rev.Edge γ :=
  Edge.mk P.dst P.src (across_rev.mpr P.across)

lemma Square.Coheres.twirl {d d' : Square n E R} {P : x.Edge γ} {Q U : y.Edge α} {V : x.Edge γ}
    (h : d.Coheres d' P Q U V) :
    d.twirl.Coheres d'.twirl (twirlEdge Q) (twirlEdge P) (twirlEdge V) (twirlEdge U) := by
  constructor
  all_goals
    simp only [Square.twirl,twirlEdge,Edge.src_mk,Edge.dst_mk]
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc]
  · rw [← h.g,mul_inv_cancel_right]
  · rw [← h.c,mul_inv_cancel_right]
  · rw [← h.b,mul_inv_cancel_right]
  · rw [← h.a,mul_inv_cancel_right]

lemma det_block_rev (x : Step n E) (e : E) (hi : Bool) (M : MatFamily n E R) :
    (x.rev.block e (!hi) M).det = (x.block e hi M).det := by
  let z : x.rev.BlockIdx e (!hi) ≃ x.BlockIdx e hi :=
    Equiv.subtypeEquivRight fun i => by cases hi <;> simp [blockPred,high_rev]
  change ((x.block e hi M).submatrix z z).det = _
  exact Matrix.det_submatrix_equiv_self ..

lemma twirlEdge_det_block (P : x.Edge γ) (e : E) (hi : Bool) :
    (x.rev.block e (!hi) (matrix (twirlEdge P).src)).det =
    (x.block e hi (matrix P.src)).det := by
  rw [det_block_rev,P.across.block_eq]
  rfl

variable {p : ℕ} [Fact p.Prime] {T : Tile p R}
  {g : Gauge n E (WittVector p R)} {u v : R}

def Tile.twirl (T : Tile p R) : Tile p R := ⟨T.t, T.ea, T.eg⟩

lemma Tile.Good.twirl (good : T.Good) : T.twirl.Good := by
  refine ⟨good.reg_t, ?_, good.reg_α, good.reg_γ⟩
  exact neg_sub T.ea T.eg ▸ good.unit.neg

lemma Chart.twirl (hx : x.rank = 1) (hy : y.rank = 1) (chart : Chart x y T g u v) :
    Chart y.rev x.rev T.twirl g⁻¹ u v := by
  refine ⟨chart.mul, ?_⟩
  rw [map_inv, center_rev hx hy]
  exact chart.span

lemma Square.K_map (d : Square n E R) (x : Step n E) (γ) (f : R →+* S) :
    (d.map f).K x (f γ) = MatFamily.map f (d.K x γ) := by
  simp only [K,Square.map,map_mul,map_shrink,← map_inv,Gauge.matrix_map]

lemma Paint.map {d e hi z} (h : Paint x y T d u v e hi z) (f : R →+* S) :
    Paint x y (T.map f) (d.map (WittVector.map f)) (f u) (f v) e hi (WittVector.map f z) := by
  constructor
  · rw [Tile.map_α, Tile.map_γ, Square.K_map, block_map,
      show (T.map f).t = f T.t from rfl, dye_map,
      ← WittVector.map_teichmuller, ← RingHom.map_det, ← map_mul, ← map_sub]
    exact map_dvd _ h.factor
  · obtain ⟨w,hw⟩ := h.unit
    refine ⟨WittVector.map f w,?_⟩
    rw [Tile.map_α,← map_mul,← map_one (WittVector.map f),← map_sub]
    exact map_dvd _ hw

lemma Paint.unit_map {d e hi z} (h : Paint x y T d u v e hi z)
    (f : WittVector p R →+* S) (hf : f T.α = 0) : IsUnit (f z) := by
  obtain ⟨w, hw⟩ := h.unit
  have e := map_dvd f hw
  rw [hf,zero_dvd_iff,map_sub,map_mul,map_one,sub_eq_zero] at e
  exact IsUnit.of_mul_eq_one _ e

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
