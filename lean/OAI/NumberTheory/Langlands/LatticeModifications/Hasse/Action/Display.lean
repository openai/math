module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Powers
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig.Average
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RelPicGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPicFr

/-!
# Mass transfer on an equivariant family of Hasse graphs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG Space _root_.CategoryTheory
open scoped TensorProduct

namespace Action
open GhostSystem.Lat

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}
    {F : Action s D} {L : s.Lat} {σ : Sig b n}
    {A : CommAlgCat.{0} k}

/-- An equivariant family of graphs. -/
structure Display (F : Action s D) (L : s.Lat) (σ : Sig b n) where
  graph {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : (F.pair L x).Graph σ
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (x : X A) (i j) :
    ((graph x).C i j).map φ.hom.toRingHom = (graph (X.map φ x)).C i j
  act {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) (i j) :
    Lat.gauge (s.mat a) ((graph (G.src.app a)).C i j) = (graph (G.tgt.app a)).C i j

def rail (F : Action s D) (L : s.Lat) (j : Fin (2*b+1)) : s.Lat :=
  (F.back L).shrink (j.val - (b : ℤ))

namespace Display

variable (z : F.Display L σ)

def C (i : σ.State) (j : Fin (2*b+1)) : s.Lat where
  atPt x := (z.graph x).C i j
  map φ x := z.map φ x i j
  act a := z.act a i j

def R (i : σ.State) : s.Lat where
  atPt x := (z.graph x).R i
  map φ x := by rw [← Pair.Graph.C_zero,← Pair.Graph.C_zero,z.map]
  act a := by rw [← Pair.Graph.C_zero,← Pair.Graph.C_zero,z.act]

def U (i : σ.State) (j : Fin (2*b)) : s.Lat :=
  (F.back (z.R (σ.go i j))).shrink (j.val - (b : ℤ))

lemma C_step (i) (j : Fin (2*b)) :
    (z.C i j.castSucc).Down (σ.rank (σ.go i j)) (z.C i j.succ) :=
  fun _ _ x => (z.graph x).C_step i j

lemma U_step (i j) : (z.U i j).Down (σ.rank (σ.go i j)) (F.rail L j.succ) :=
  fun _ _ x => (z.graph x).U_step i j

lemma enter (i) (j : Fin (2*b)) : z.C i j.castSucc ≤ z.U i j :=
  fun _ _ x => (z.graph x).enter i j

lemma C_le (i j) : z.C i j ≤ F.rail L j :=
  fun _ _ x => (z.graph x).C_le i j

lemma C_zero (i) : z.C i 0 = z.R i :=
  GhostSystem.Lat.ext fun _ _ x => (z.graph x).C_zero i

lemma C_last (i) : z.C i (Fin.last _) = F.rail L (b:=b) (Fin.last _) :=
  GhostSystem.Lat.ext fun _ _ x => (z.graph x).C_last i

lemma R_top : z.R ⊤ = L :=
  GhostSystem.Lat.ext fun _ _ x => (z.graph x).R_top

lemma R_step (i) : (z.R i).Down (σ.rank i) (L.shrink 1) :=
  fun _ _ x => (z.graph x).R_step i

lemma C_near (i j) : L.Near (z.C i j) := by
  induction j using Fin.induction with
  | zero => rw [z.C_zero]; exact (near_shrink ..).trans (z.R_step i).near.symm
  | succ j ih => exact ih.trans (z.C_step i j).near

def diff (i j) :=
  (z.U i j).relPic (F.rail L j.succ) -
  (z.C i j.castSucc).relPic (z.C i j.succ)

end Display

def gaugeT (F : Action s D) : (s.fr (-(D : ℤ))).ReGauge s where
  mat := F.T
  map φ x := (F.map φ x).symm
  comm := F.act

variable [RelPicAPI p k] [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

lemma relPic_back (F : Action s D) {M : s.Lat} (h : L.Near M) :
    p^D • (F.back L).relPic (F.back M) = L.relPic M := by
  have e (L : s.Lat) : F.back L = (L.fr (-(D:ℤ))).gauge F.gaugeT := rfl
  rw [e,e,(h.fr _).relPic_gauge,h.relPic_fr, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul,
    zpow_neg,zpow_natCast,Nat.cast_pow,mul_inv_cancel₀,one_smul]
  exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

lemma relPic_rail (h : F.Margin L b) (hq : 1 < p^D) (i : ℤ) :
    L.relPic (L.shrink i) = 0 ∧ (F.back L).relPic ((F.back L).shrink i) = 0 := by
  have e : L.relPic (L.shrink i) = (F.back L).relPic ((F.back L).shrink i) := by
    have h₁ := near_shrink i L
    have h₂ := near_shrink i (F.back L)
    apply add_right_cancel (b := L.relPic (F.back L))
    nth_rw 1 [← h.near.relPic_shrink i]
    rw [h₁.relPic_add (h₁.symm.trans (h.near.trans h₂)), ← h.near.relPic_add h₂, add_comm]
  rw [e,and_self]
  have he := F.relPic_back (near_shrink i L)
  rw [F.back_shrink,e] at he
  have pos : (1:ℚ) < (p^D : ℕ) := by exact_mod_cast hq
  apply smul_right_injective _ (sub_pos.mpr pos).ne'
  dsimp only
  rw [smul_zero,sub_smul,Nat.cast_smul_eq_nsmul,he,one_smul,sub_self]

namespace Display
variable (z : F.Display L σ) (h : F.Margin L b) (hq : 1 < p^D)
include h hq

lemma sum_src (i) :
    ∑ j : Fin (2*b), (z.C i j.castSucc).relPic (z.C i j.succ) =
      -(F.back L).relPic L - L.relPic (z.R i) := by
  have e (j : Fin (2*b)) :
      (z.C i j.castSucc).relPic (z.C i j.succ) =
        L.relPic (z.C i j.succ) - L.relPic (z.C i j.castSucc) :=
    (eq_sub_iff_add_eq').mpr ((z.C_near ..).relPic_add (z.C_step i j).near)
  have tel := (Fin.sum_univ_castSucc (fun j => L.relPic (z.C i j))).symm.trans
    (Fin.sum_univ_succ _)
  rw [z.C_last,z.C_zero,rail,← h.near.relPic_add (near_shrink ..),
    (relPic_rail h hq _).2,add_zero] at tel
  simp_rw [e]
  rw [Finset.sum_sub_distrib,h.near.symm.relPic_neg]
  exact (sub_eq_sub_iff_add_eq_add).mpr (by rw [add_comm,← tel,add_comm])

lemma tgt (i j) : p^D • (z.U i j).relPic (F.rail L j.succ) = - L.relPic (z.R (σ.go i j)) := by
  have e : F.rail L j.succ =
      (F.back (L.shrink 1)).shrink (j.val - (b : ℤ)) :=
    GhostSystem.Lat.ext fun _ _ x => ((F.pair L x).lift_floor j).symm
  have t := (z.R_step (σ.go i j)).near
  rw [e, U, (F.back_near t).relPic_shrink,F.relPic_back t,
    eq_neg_iff_add_eq_zero,add_comm,((near_shrink ..).trans t.symm).relPic_add t]
  exact (relPic_rail h hq _).1

lemma diff_mass (w : σ.Weights (p^D)) :
    ∑ i, w.w i • ∑ j, z.diff i j = w.N • (F.back L).relPic L := by
  apply w.average (by omega) (fun i => L.relPic (z.R i)) _ _ (by rw [z.R_top,relPic_self])
  intro i
  simp only [diff,Finset.sum_sub_distrib,z.sum_src h hq,smul_sub,smul_neg,Finset.smul_sum,
    z.tgt h hq,Finset.sum_neg_distrib]
  abel

end Display

lemma root_pull {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
    {f : Y ⟶ X} (u : H.Map G f) (h : F.Margin L b) :
    EPic.pullQ u (F.root L) = (F.pull u).root (L.pull u) := by
  rw [root,map_smul,h.near.symm.pull_relPic]
  rfl

end Action
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
