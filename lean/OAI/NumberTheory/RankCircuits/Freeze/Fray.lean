/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Pas.Pack.Density
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hawser
public import OAI.NumberTheory.RankCircuits.Archive.Lane
public import OAI.NumberTheory.RankCircuits.Marker.Realizes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Pas Square HX

set_option synthInstance.maxSize 4096

namespace Fray

variable (z : Station)

@[internal] def line (P : zMat z.L) : z.mat := ★(icast _ P)

def cord [HIdx z.L] : Hawser z z.L where
  map := line z
  legal_map := by legal
  map_add P Q := by standardize; ext; simp [icast_apply]
  map_mul P Q := by standardize; convert icast_mul ..
  map_one := by standardize; convert icast_one ..
  ok P := by standardize; exact integral_icast _ P
  height P := by
    have h := z.finite
    standardize with h
    let := @Fintype.ofFinite _ h
    exact (icast_zHeight ..).le

variable {z} {A B : z.branch}

theorem mul_congr [HIdx z.L] (c : Swatch z.L)
    (e : ∀ j, c j = std true → ∀ σ i, A σ i j = B σ i j) :
    A * z.vert (line z (zMask c)) = B * z.vert (line z (zMask c)) := by
  standardize with e
  funext σ
  ext i j
  simp only [Pi.mul_apply,Matrix.mul_apply,icast_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases kj : k = j
  · subst k
    rw [Matrix.diagonal_apply_eq]
    split
    · rw [e _ (by assumption)]
    · simp
  · simp [kj]

variable {L : Obj.{0}} [HIdx L] [Nonempty L] {s : Slot}

theorem congr_cold [Testable L] (hs : z.Live s) (hA : z.CheapB A) (hB : z.CheapB B)
    (hL : z.G.Mod (hlog (hcard L))) (x : HP z.L L) (c : Swatch L)
    (hc : z.G.res (density c) = 1)
    (e : ∀ j, c (hpGet x j) = std true → ∀ σ i, A σ i j = B σ i j) :
    z.br s A = z.br s B := by
  let := HIdx.classical z.L
  let m := icomp c (hpGet x)
  let D := z.vert (line z (zMask m))
  have hd : z.CheapB D := (z.cheapB_vert _).mpr ((cord z).cheap
    (((cord z).cold_covers hs).ok_mask m))
  have eq : A * D = B * D := mul_congr m (fun j h => e j (by rwa [icomp_apply] at h))
  have mul : (z.br s A).comp (z.br s D) = (z.br s B).comp (z.br s D) := by
    rw [← z.br_mul hs hA hd, ← z.br_mul hs hB hd, eq]
  have r := (((cord z).cold_covers hs).focus x).rank_mask hL c
  rw [Board.focus_mask,hc,mul_one] at r
  have full : (z.br s D).Surjective := Hom.surjective_iff_dim_le_rank.mpr r.ge
  ext y
  obtain ⟨p,rfl⟩ := full y
  rw [← Hom.comp_apply,mul,Hom.comp_apply]

end Fray

@[internal] def mainTile (z : Archive) : HP z.main.L Tile :=
  ★(Pas.Port.snd.sub (Pas.Port.fst.sub (Pas.Port.fst.sub Pas.Port.fst)))

open scoped Classical in
@[internal] def frayMark (p : IPred Tile) : Swatch Tile := ★(fun b => decide (p b))

theorem fray_ratio (p : IPred Tile) :
    1 - density (frayMark p) = badRatio p := by
  rw [← density_toggle]
  standardize
  classical
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← Finset.sum_boole]
  simp

variable {z : Archive} {s : Slot}

theorem fray {A B : z.main.branch} (hs : z.main.Live s)
    (hA : z.main.CheapB A) (hB : z.main.CheapB B)
    (e : MostTiles fun b => ∀ j, hpGet (mainTile z) j = b → ∀ σ i, A σ i j = B σ i j) :
    z.main.br s A = z.main.br s B := by
  obtain ⟨p,t,eq⟩ := e
  refine Fray.congr_cold hs hA hB ?_ (mainTile z) (frayMark p) ?_ ?_
  · rw [show hcard Tile = tileCount by standardize; simp]
    trop [tileCount_log]
  · have k : density (frayMark p) = 1 - badRatio p := by rw [← fray_ratio]; ring
    rtrop
  · have mem (b) : frayMark p b = std true → b ∈ p := by standardize; simp
    exact fun j h => eq _ (mem _ h) j rfl

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
