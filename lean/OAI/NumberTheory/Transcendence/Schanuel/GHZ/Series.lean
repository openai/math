module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Models
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber

/-!
# Series and gates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Matrix ShiftedLattice

lemma gen_ext {X : Type} {a b : Gen X} (h : a.portLayout = b.portLayout)
    (k : HEq a.mat b.mat) : a = b :=
  (Gen.mk.injEq ..).mpr ⟨h, k⟩

lemma pp_push {X Y : Type} [Fintype X] (g : Gen X) (M : Matrix Y X ℂ)
    (hs : Surj M) :
    (g.push M hs).pp = g.pp.push M hs := by
  unfold Gen.pp PP.push
  congr 1
  refine gen_ext rfl ?_
  apply heq_of_eq
  apply Matrix.ext
  rintro (e | y) p
  · cases e
  change (M * g.mat) y p = (fromBlocks (_ : Matrix Empty Empty ℂ) 0 0 M *
    (show Matrix (Empty ⊕ X) g.portLayout.port ℂ from g.pp.gen.mat)) (.inr y) p
  rw [mul_apply, mul_apply, Fintype.sum_sum_type]
  simp only [fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    fromBlocks_apply₂₂]
  rfl

namespace Tile
variable {X Y : Type} (a : Tile X)

lemma player_eq (h : a.pay = 0) (t : ℝ) : a.player t = a.gen := by
  refine gen_ext rfl ?_
  apply heq_of_eq
  change a.factor t • a.gen.mat = _
  simp [factor, h]

lemma player_push [Fintype X] (M : Matrix Y X ℂ) (hs : Surj M) (t : ℝ) :
    (a.push M hs).player t = (a.player t).push M hs := by
  refine gen_ext rfl ?_
  apply heq_of_eq
  exact (Matrix.mul_smul ..).symm

lemma rows_eq_push [Fintype X] [DecidableEq X] (e : X ≃ Y) (hs : Surj (e.pmat ℂ)) :
    a.rows e.symm = a.push (e.pmat ℂ) hs := by
  unfold rows push
  congr 1
  refine gen_ext rfl ?_
  exact heq_of_eq (e.pmat_mul _).symm

end Tile

variable {ι : Type} {s : Season ι} (m : Model s)

namespace Series
variable {X Y : ThermalReg s.thermalScale} (p : Series s X)

abbrev broadcast (p : Series s X) (m : Model s) (j : m.κ) : Gen ((m.post X) j) :=
  (p.tile (m.ix j)).player (m.W.t j)

lemma rep_pp (j) : (p.rep m).pp j = (p.broadcast m j).pp := rfl

lemma rep_wire (a : ℝ) :
    ((wire X a).rep m) = Rep.wire m.W (m.post X) _ (mildPos m.W a) := by
  apply Rep.ext; intro j
  rw [rep_pp, Rep.wire_pp, m.eps, broadcast, Tile.player_eq _ rfl]
  rfl

lemma lat_wire (a : ℝ) :
    (wire X a).lat m = (Rep.wire m.W (m.post X) _ (mildPos m.W a)).lat := by
  rw [lat, rep_wire]

lemma lat_wire_zero : (wire X 0).lat m = origin m.W (m.post X) := by
  rw [lat_wire]
  change _ = (Rep.origin _ _).lat
  congr 1
  apply Rep.ext; intro j
  rw [Rep.wire_pp, zero_mul]
  rfl

lemma small_wire (a : ℝ) : ((wire X a).lat m).Small := by
  rw [lat_wire]
  exact (Rep.small_wire ..).lat

variable [Sound]

lemma lat_gate (q : Series s Y) (d : m.post X ⇝ m.post Y)
    (h : ∀ j, q.tile (m.ix j) = (p.tile (m.ix j)).push (d.mat j) (d.surj j)) :
    q.lat m = d.act (p.lat m) := by
  rw [MatrixIso.act, lat, lat, ← Rep.rescale_lat, ← Rep.push_lat]
  congr 1
  apply Rep.ext; intro j
  rw [rep_pp, Rep.push_pp, Rep.rescale_pp, rep_pp,
    broadcast, broadcast, h, Tile.player_push, pp_push]

lemma lat_relabel (e : ∀ i, X i ≃ Y i) :
    (p.relabel e).lat m =
      (MatrixIso.perm (fun j => e (m.ix j)) : m.post X ⇝ m.post Y).act (p.lat m) :=
  lat_gate m p _ _ fun _ => Tile.rows_eq_push ..

lemma lat_wing (c : ∀ i, Config (X i)) :
    (p.wing c).lat m =
      (GHZ.wing (m.post X) (fun j => c (m.ix j))).act (p.lat m) :=
  lat_gate m p _ _ fun _ => rfl

end Series

section
variable [Sound] {W : Env ι} {A B : ThermalReg W.thermalScale}

lemma call_bulk {X : Frame ι} {d e : Bulk ι}
    (x x' : Lat W d X) (h : d = e) :
    call (x.rescale (Pace.fits_of_eq h)) (x'.rescale (Pace.fits_of_eq h)) = call x x' := by
  subst e; rw [Lat.rescale_self, Lat.rescale_self]

lemma call_gate_le (d : A ⇝ B) (x x' : Floor W A) :
    call (d.act x) (d.act x') ≤ call x x' := by
  intro r
  rw [← call_bulk x x' d.bulk_eq]
  exact Lat.call_push ..

lemma gate_inverse (d : A ⇝ B) (x : Floor W A) :
    (invG d).act (d.act x) = x := by
  rw [MatrixIso.act, MatrixIso.act, Lat.rescale_push, Lat.rescale_rescale,
    Lat.rescale_self, Lat.push_push]
  exact (Lat.push_congr x (.of_forall fun i => d.backward i)).trans x.push_one

lemma call_gate (d : A ⇝ B) (x x' : Floor W A) :
    call (d.act x) (d.act x') = call x x' :=
  le_antisymm (call_gate_le d x x') (by
    have h := call_gate_le (invG d) (d.act x) (d.act x')
    rwa [gate_inverse, gate_inverse] at h)

lemma same_gate [HasCellAction] {x : Floor W A} (h : Same (origin W A) x) (d : A ⇝ B) :
    Same (origin W B) (d.act x) := by
  have h₀ := (run d (cellO W A)).same
  rw [Cell.run_val, val_cellO] at h₀
  apply h₀.trans
  simpa only [Same, Thin, call_gate] using h

end

namespace Tile
open scoped Kronecker
variable {X X' Y Y' : Type}

lemma player_prod (a : Tile X) (b : Tile Y) (t : ℝ) :
    (a.prod b).player t = (a.player t).prod (b.player t) := by
  refine gen_ext rfl ?_
  apply heq_of_eq
  change (a.prod b).factor t • (a.gen.mat ⊗ₖ b.gen.mat) =
    (a.factor t • a.gen.mat) ⊗ₖ (b.factor t • b.gen.mat)
  rw [smul_kronecker, kronecker_smul, smul_smul]
  have h : (a.prod b).factor t = a.factor t * b.factor t := by
    simp only [factor, prod, add_div, Real.exp_add, Complex.ofReal_mul]
  rw [h]

lemma push_one [Fintype X] [DecidableEq X] (a : Tile X) : a.push 1 Surj.one = a := by
  cases a
  unfold push
  congr 1
  exact gen_ext rfl (heq_of_eq (Matrix.one_mul ..))

lemma prod_push [Fintype X] [Fintype Y] (a : Tile X) (b : Tile Y)
    (m : Matrix X' X ℂ) (n : Matrix Y' Y ℂ) hm hn h :
    (a.push m hm).prod (b.push n hn) = (a.prod b).push (m ⊗ₖ n) h := by
  unfold prod push
  congr 1
  exact gen_ext rfl (heq_of_eq (Matrix.mul_kronecker_mul ..))

end Tile

namespace Series
variable {X Y : ThermalReg s.thermalScale} (p : Series s X) (q : Series s Y)

lemma broadcast_prod (j) :
    (p.prod q).broadcast m j = (p.broadcast m j).prod (q.broadcast m j) :=
  Tile.player_prod ..

lemma relabel_prod {X' Y' : ThermalReg s.thermalScale} (e : ∀ i, X i ≃ X' i) (f : ∀ i, Y i ≃ Y' i) :
    ((p.prod q).relabel (fun i => (e i).prodCongr (f i))) =
      (p.relabel e).prod (q.relabel f) := rfl

variable [Sound]

lemma lat_prod_wing (c : ∀ i, Config (Y i)) :
    (p.prod (q.wing c)).lat m =
      ((idG : m.post X ⇝ m.post X) ⨷ GHZ.wing (m.post Y) (fun j => c (m.ix j))).act
      ((p.prod q).lat m) := by
  apply lat_gate
  intro j
  exact (congrArg (fun t => Tile.prod t _) (Tile.push_one _).symm).trans (Tile.prod_push ..)

lemma lat_wing_prod (c : ∀ i, Config (X i)) :
    ((p.wing c).prod q).lat m =
      (GHZ.wing (m.post X) (fun j => c (m.ix j)) ⨷ (idG : m.post Y ⇝ m.post Y)).act
      ((p.prod q).lat m) := by
  apply lat_gate
  intro j
  exact (congrArg (Tile.prod _) (Tile.push_one _).symm).trans (Tile.prod_push ..)

lemma relabel_lat_congr {p p' : Series s X} (h : p.lat m = p'.lat m) (e : ∀ i, X i ≃ Y i) :
    (p.relabel e).lat m = (p'.relabel e).lat m := by
  rw [lat_relabel, lat_relabel, h]

lemma wing_lat_congr {p p' : Series s X} (h : p.lat m = p'.lat m) (c : ∀ i, Config (X i)) :
    (p.wing c).lat m = (p'.wing c).lat m := by
  rw [lat_wing, lat_wing, h]

lemma lat_wing_wing (c : ∀ i, Config (X i)) :
    ((p.wing c).wing c).lat m = p.lat m := by
  rw [lat_wing, lat_wing]
  exact gate_inverse _ _

lemma call_relabel (p' : Series s X) (e : ∀ i, X i ≃ Y i) :
    call ((p.relabel e).lat m) ((p'.relabel e).lat m) = call (p.lat m) (p'.lat m) := by
  rw [lat_relabel, lat_relabel, call_gate]

lemma call_wing (p' : Series s X) (c : ∀ i, Config (X i)) :
    call ((p.wing c).lat m) ((p'.wing c).lat m) = call (p.lat m) (p'.lat m) := by
  rw [lat_wing, lat_wing, call_gate]

end Series
