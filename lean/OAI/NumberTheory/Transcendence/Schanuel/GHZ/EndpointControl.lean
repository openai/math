module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Models
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LiteralProduct
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeMaps

/-!
# Unitary control at GHZ endpoints

On the product of
* a positively oriented GHZ (label X),
* a wire at **either** endpoint of its temperature interval (label Y),

we can run, preserving the value in the lattice, any unitary on X,Y
controlled by X. Run the matrix locally at the corresponding port.
The other port's X label is consistent by the control condition.

This module also records unitary invariance at any wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Matrix Circuit
open scoped Kronecker Matrix.Norms.L2Operator

/-- Run visibly on a row probe. Group all the data slots into a
working port equal to the row plus some redundant data; matrix only
mixes rows with the same redundancy. -/
private lemma control_matrix {A B P : Type} [Fintype A] [Fintype P] [DecidableEq B]
    (f : A → P) (tag : A → B) (slots : P → A × B)
    (inj : Function.Injective slots) (ok : ∀ i, slots (f i) = (i, tag i))
    (G : Matrix A A ℂ) (hz : ∀ i j, tag i ≠ tag j → G i j = 0) :
    probe f * (G ⊗ₖ (1 : Matrix B B ℂ)).submatrix slots slots = G * probe f := by
  classical
  rw [probe_mul]
  ext i p
  rw [submatrix_apply, submatrix_apply, id_eq, ok]
  obtain ⟨j, t, e⟩ : ∃ j t, slots p = (j, t) := ⟨_, _, rfl⟩
  rw [e, kroneckerMap_apply, one_apply, mul_apply, Finset.sum_eq_single j]
  · rw [probe_apply, ← inj.eq_iff, ok, e]
    by_cases h : tag i = tag j
    · simp [h]
    · simp [hz i j h]
  · intro k _ hk
    rw [probe_apply, ← inj.eq_iff, ok, e]
    simp [hk]
  · simp

private lemma cost_submatrix (t : ℝ) {m n : PortLayout} (slots : m.port → n.port)
    (inj : Function.Injective slots) (hl : m.net.Local n.net slots)
    {K : Matrix n.port n.port ℂ} (h : Cost t n n K 0) :
    Cost t m m (K.submatrix slots slots) 0 := by
  have hp := Cost.probe t inj hl
  simpa only [mul_probe, probe_mul, submatrix_submatrix, Function.id_comp, Function.comp_id,
    add_zero] using (hp.mul h).mul hp.transpose

private def Free {A : Type} [Fintype A] (t : ℝ) (g : Gen A) (G : Matrix A A ℂ) :=
  ∃ K, Cost t g.portLayout g.portLayout K 0 ∧ g.pp.Action g.pp G K

private lemma control_free {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (t : ℝ) (g : Gen A) (c : ℂ)
    (f : A → g.portLayout.port) (hg : g.mat = c • probe f)
    (b : ℝ) (n : PortLayout) (tag : A → n.port) (slots : g.portLayout.port → A × n.port)
    (inj : Function.Injective slots) (ok : ∀ i, slots (f i) = (i, tag i))
    (hl : g.portLayout.net.Local ((PortLayout.atom b A).prod n).net slots)
    (G : Matrix A A ℂ) (hz : ∀ i j, tag i ≠ tag j → G i j = 0)
    (hu : ‖G‖ ≤ 1) : Free t g G := by
  classical
  have h := (Cost.atom t b hu).kron (Cost.one t n)
  rw [add_zero] at h
  refine ⟨_, cost_submatrix t _ inj hl h, ?_⟩
  intro v x hx
  rw [PP.sol_pp] at hx ⊢
  rw [← hx, mulVec_mulVec, mulVec_mulVec, hg, smul_mul, Matrix.mul_smul,
    control_matrix f tag slots inj ok G hz]

private lemma unitary_bound {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    {G : Matrix A A ℂ} (h : Gᴴ * G = 1) : ‖G‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary (U := G) ⟨h, mul_eq_one_comm.mp h⟩).le

section
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

private lemma curtain_probe (a b d t : ℝ) :
    let p := (Tile.curtain X a d).prod (Tile.wire Y b)
    (p.player t).mat =
      p.factor t • probe (fun (x, y) => ((x,x),y)) := by
  classical
  intro p
  suffices p.gen.mat = probe (fun (x, y) => ((x,x),y)) from congrArg (p.factor t • ·) this
  ext ⟨x, y⟩ ⟨z, v⟩
  change (Tile.curtain X a d).gen.mat x z * (Gen.wire b Y).mat y v = _
  rw [Tile.curtain_mat, Gen.wire_mat, one_apply, probe_apply]
  rw [Prod.mk.injEq]
  by_cases hx : z = (x,x)
  · rw [ite_eq_left hx, and_iff_right hx.symm, one_mul]
  · rw [ite_eq_right hx, zero_mul, ite_eq_right (fun h => hx h.1.symm)]

private lemma endpoint_free [DecidableEq (X × Y)] (t : ℝ) (c : Config X)
    {a b d : ℝ} (had : a ≤ d) (h : b = a ∨ b = d)
    {G : Matrix (X × Y) (X × Y) ℂ} (hu : Gᴴ * G = 1)
    (hz : ∀ i j : X × Y, i.1 ≠ j.1 → G i j = 0) :
    Free t (((Tile.signed c a d).prod (Tile.wire Y b)).player t) G := by
  rw [Tile.signed, ite_eq_left had]
  rcases h with rfl | rfl
  · refine control_free t _ _ _ (curtain_probe ..) b (.atom d X) Prod.fst
      (fun ((x,z),y) => ((x,y),z)) ?_ (fun _ => rfl) ?_ G hz (unitary_bound hu)
    · exact Function.LeftInverse.injective (g := fun ((x,y),z) => ((x,z),y)) fun _ => rfl
    · exact fun _ _ _ h => ⟨fun e => Prod.ext (h.1.1 e) (h.2 e), h.1.2⟩
  · refine control_free t _ _ _ (curtain_probe ..) b (.atom a X) Prod.fst
      (fun ((x,z),y) => ((z,y),x)) ?_ (fun _ => rfl) ?_ G hz (unitary_bound hu)
    · exact Function.LeftInverse.injective (g := fun ((z,y),x) => ((x,z),y)) fun _ => rfl
    · exact fun _ _ _ h => ⟨fun e => Prod.ext (h.1.2 e) (h.2 e), h.1.1⟩

end

variable [Sound] {ι : Type}

private lemma fixed {W : Env ι} {X : ThermalReg W.thermalScale}
    {p : Rep W X.bulk X.toFrame} {g : X ⇝ X}
    (hu : ∀ i, (g.mat i)ᴴ * g.mat i = 1) (h : p.Lit p g.mat) :
    g.act (W := W) p.lat = p.lat := by
  rw [MatrixIso.act, Lat.rescale_self]
  refine ShiftedLattice.eq_of_le_of_vol (Lat.push_le.mpr h.lat_arrow) ?_
  exact (Lat.vol_push_unitary _ _ _ _ (fun i => mul_eq_one_comm.mp (hu i)) hu).ge

theorem fixed_wire {W : Env ι} {X : ThermalReg W.thermalScale} {g : X ⇝ X}
    (hu : ∀ i, (g.mat i)ᴴ * g.mat i = 1)
    {z : ι → ℝ} (hz : W.Mild (fun i => |z i| / W.eps i)) :
    g.act (Rep.wire W X z hz).lat = (Rep.wire W X z hz).lat := by
  apply fixed hu
  exact Rep.wire_contraction X X (M := g.mat) hz (Pace.fits_of_eq rfl)
    (.of_forall fun i => unitary_bound (A := X i) (G := g.mat i) (hu i))

theorem fixed_endpoint {s : Season ι} {m : Model s} {X Y : ThermalReg s.thermalScale}
    {g : m.post (X ◇ Y) ⇝ m.post (X ◇ Y)}
    (hu : ∀ j, (g.mat j)ᴴ * g.mat j = 1)
    (hz : ∀ j (p q : X (m.ix j) × Y (m.ix j)), p.1 ≠ q.1 → g.mat j p q = 0)
    (c : ∀ i, Config (X i)) {a b d : ℝ} (had : a ≤ d) (h : b = a ∨ b = d) :
    let x := ((Series.signed c a d).prod (Series.wire Y b)).lat m
    g.act x = x := by
  apply fixed hu
  apply Rep.lit_of_cost_zero
  intro j
  exact endpoint_free (m.W.t j) (c (m.ix j))
    (mul_le_mul_of_nonneg_right had (s.eps_pos (m.ix j)).le)
    (h.imp (congrArg (· * s.eps (m.ix j))) (congrArg (· * s.eps (m.ix j))))
    (hu j) (hz j)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width
