module
public import OAI.NumberTheory.ShaFiniteness.Jets.Label
public import OAI.NumberTheory.ShaFiniteness.Jets.Tests
public import OAI.NumberTheory.ShaFiniteness.Jets.Postage
public import OAI.NumberTheory.ShaFiniteness.Jets.Overlap

/-!
## Path comparisons and endpoint comparison

Single term, before controlled twists.
Every matrix in these certificates admits the requisite global heights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Stamp Filter Classical

variable {E : Geo} {K : Amb} [NumberField K] {d n : ℕ} [NeZero d] {P : Pt}

namespace Patch
variable {b c : Pt}

lemma ends (p : Patch E K d n P b c) (hp : P ∈ Defined E K)
    (hd : grid d ≤ Defined E K) {z : ℂ} (hz : z ∈ K) :
    ∀ᶠ x in postage E, ∀ j (i v : Coord d j),
      x.Label K j (i.1=v.1) ((z^j • p.left (Read.here E P) j) i v) ∧
      x.Label K j (i.1=v.1) (p.right ℂ j i v) := by
  apply Postage.boost 47
  filter_upwards [
    GridFunds.eventual hp hd p.based.inv p.unitP.inv,
    GridFunds.eventual (zero_mem _) hd p.based p.unit0,
    Postage.scalar E (le_alg K hz)] with x hL hR hx j i v
  refine ⟨((hL.here n i v).scale hz hx j).raise (by omega), ?_⟩
  rw [right, show Read.constantAt E 0 ℂ = Read.here E 0 by ext; simp]
  exact (hR.here n i v).raise (by omega)

lemma sides (p : Patch E K d n 0 b c) (a : Arc E K) {L : Chart E 0} (hL : L.Based K)
    (hd : grid d ≤ Defined E K) {z : ℂ} (hz : z ∈ K) :
    ∀ᶠ x in postage E, ∀ j k (i v : Leaf d j k),
      x.Label K (j+k) (edge i v) ((z^j • p.before a L j k) i v) ∧
      x.Label K (j+k) (edge i v) (p.after a L j k i v) := by
  apply Postage.boost 200
  filter_upwards [
    GridFunds.eventual (zero_mem _) hd p.based.inv p.unitP.inv,
    GridFunds.eventual (zero_mem _) hd p.based p.unit0,
    Postage.scalar E (le_alg K hz),
    Postage.ready hL, Postage.ready a.hL, Postage.ready a.hM,
    Postage.ready (Chart.based_std hL.point),
    Postage.funded (some a), Postage.funded (E := E) (K := K) none]
      with x hP hQ hx h hf hg hs ha h0 j k i v
  constructor
  · have hs' := rows_label (S := (a.change L k).toAlgHom)
      (fun _ r => hg.change hs (fun b => h.change_pow hf b r) _)
      (fun _ => a.change_based hL ((based_ind _).pow _))
      (d := d) (j := j)
    rw [before,left,← along_some]
    exact ((label_mul_rows (hP.path n ha) hs' i v).1.scale hz hx j).raise (by omega)
  · exact (label_mul_rows (hQ.path n h0)
      (rows_label (S := (a.change L k).symm.toAlgHom)
        (fun _ r => hf.change h (fun b => hs.change_pow hg b r) _)
        (fun _ => a.change_based_symm hL ((based_ind _).pow _)))
      i v).2.raise (by omega)

end Patch

variable {u : Param} [IsGalois ℚ K] {A : Arena E u K} (F : Fixture A d)

namespace Fixture

variable (c : Caliber E u)

private lemma scaled {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hu : IsUnit B) (j) :
    IsUnit ((c.m:ℂ)⁻¹ ^ (j:ℕ) • B) := by
  rw [Algebra.smul_def]
  exact (((isUnit_iff_ne_zero.mpr (inv_ne_zero (NeZero.ne _))).pow _).map _).mul hu

private lemma cancel_scaled {ι : Type} [Fintype ι] (j : ℕ) (P Q : Matrix ι ι ℂ) :
    ((c.m:ℂ)⁻¹ ^ j • P) * ((c.m:ℂ)^j • Q) = P * Q := by
  rw [Matrix.smul_mul,Matrix.mul_smul,inv_pow,inv_smul_smul₀ (pow_ne_zero _ (NeZero.ne _))]

lemma endpoint (t : u.Γ) (n : ℕ) :
    ∃ cost : ℝ, ∀ j, Dyad j → n ∣ j →
      ∃ L R : Block d j K,
        Margin (fun x y => x.1 = y.1) (j * cost) L ∧
        Margin (fun x y => x.1 = y.1) (j * cost) R ∧
        (F.stem (A.iso t) j - L * (c.arch A).tor d j t * R).rank ≤ j/n * d^2 := by
  have hp := F.site_grid (A.iso t).property
  have hp' := (reference A F.dvd).site_grid (A.iso t).property
  obtain ⟨p⟩ := Patch.exists_patch n F.mem A.b15_mem A.b15_order F.avoid.ne hp.avoids.ne hp'.avoids.ne
  obtain ⟨cost,k⟩ := Postage.margin K
    (p.ends hp.point F.grid_le (inv_mem (natCast_mem K c.m)))
  refine ⟨cost, fun j hj hd => ?_⟩
  obtain ⟨L,hl,l⟩ := k (scaled c (p.left_unit (Read.here _ _) j) j)
    (r := fun x y => x.1 = y.1) (fun _ h i v => (h j i v).1)
  obtain ⟨R,hr,r⟩ := k (p.right_unit j)
    (r := fun x y => x.1 = y.1) (fun _ h i v => (h j i v).2)
  refine ⟨L,R,l,r,?_⟩
  rw [((hp.stem_copy hj).sub ((hl.mul (c.tor A F.dvd hj t)).mul hr)).rank,
    cancel_scaled]
  exact (p.compare hd _ _ (hp.safe hj).clear (hp'.safe hj).clear rfl rfl _).rank

lemma ordinary (hp : F.Site P) (n : ℕ) (a : Arc E K) :
    ∃ cost : ℝ, ∀ j, Dyad j → n ∣ j → ∀ k,
      ∃ L R : LeafMat K d j k,
        Margin edge (((j+k:ℕ):ℝ) * cost) L ∧
        Margin edge (((j+k:ℕ):ℝ) * cost) R ∧
        (F.forward P (some a) j k -
          L * (c.arch A).formal d j k * R * F.forward P none j k).rank ≤ j/n * d^2 * k := by
  obtain ⟨p⟩ := Patch.exists_patch n (add_mem F.mem (nsmul_mem hp.point d))
    A.b15_mem A.b15_order hp.avoids.ne
    (d := d) (P := 0) (by simpa using hp.avoids.ne) (by simpa using A.avoid_fifteen.ne)
  let L₀ := Chart.scaled E 0 c.m
  obtain ⟨cost,k₀⟩ := Postage.margin K
    (p.sides a (Chart.based_scaled c.m (zero_mem _)) F.grid_le (inv_mem (natCast_mem K c.m)))
  refine ⟨cost, fun j hj hd k => ?_⟩
  obtain ⟨L,hl,l⟩ := k₀ (scaled c (p.before_unit a L₀ j k) j)
    (fun _ h i v => (h j k i v).1)
  obtain ⟨R,hr,r⟩ := k₀ (p.after_unit a L₀ j k)
    (fun _ h i v => (h j k i v).2)
  refine ⟨L,R,l,r,?_⟩
  rw [((hp.forward_copy _ hj k).sub
      (((hl.mul (c.formal A F.dvd hj)).mul hr).mul (hp.forward_copy none hj k))).rank,
    Packet.test, cancel_scaled, spray, spray]
  rw [show along P (none : Option (Arc E K)) k = Read.constantAt _ _ _ by rfl,
    Packet.transfer_constantAt]
  exact p.ordinary a L₀ hd k _ _ (hp.safe hj) rfl rfl

lemma substitution (hp : F.Site P) (a : Option (Arc E K)) :
    ∃ cost : ℝ, ∀ j, Dyad j → ∀ k,
      ∃ Q : LeafMat K d j k,
        Tag Q (((j+k:ℕ):ℝ) * cost) ∧ (∀ x y, Q x y ≠ 0 →
          edge x y ∧ y.1.2.val + x.2.val ≤ x.1.2.val + y.2.val) ∧
        ∀ x y, (F.forward P a j k - Q * F.forward P none j k) x y ≠ 0 →
          j + x.2.val ≤ x.1.2.val + y.2.val := by
  have h : ∀ᶠ x in postage E, ∀ j k i v,
      x.Paid (j+k) (flat ((along P a k).overlap d j) i v) := by
    apply Postage.boost 96
    filter_upwards [Postage.funded a] with x hx j k i v
    rw [flat_coeff]
    split
    · rw [Read.overlap_apply]
      split
      · exact (hx.move (x.param.pow _) _ _).raise (by omega)
      · rw [map_zero]; exact paid_zero
    · exact paid_zero
  obtain ⟨cost,-,t⟩ := Postage.tag (K := K) h
  refine ⟨cost, fun j hj k => ?_⟩
  have hc := copy_of_mem (flat_mem (Read.overlap_based (d := d) (j := j) _
    (based_along hp.point a k)))
  refine ⟨_,t _ _ (fun _ h i v => by rw [hc i v]; exact h j k i v), ?_, ?_⟩
  · intro x y ne
    have ne' : flat ((along P a k).overlap d j) x y ≠ 0 :=
      fun e => ne (Subtype.ext ((hc x y).trans e))
    refine ⟨?_, Read.overlap_total _ _ _ ne'⟩
    rw [flat_coeff, Read.overlap_apply] at ne'
    split_ifs at ne' with h h'
    · exact ⟨h',h⟩
    · exact (ne' (map_zero _)).elim
    · exact (ne' rfl).elim
  · intro x y ne
    have hc' := ((hp.forward_copy a hj k).sub (hc.mul (hp.forward_copy none hj k))) x y
    rw [spray, spray, show along P (none : Option (Arc E K)) k = Read.constantAt _ _ _ by rfl,
      Packet.transfer_constantAt,Jet.algebraMap_eq] at hc'
    exact Packet.overflow _ _ (hp.safe hj).clear _ _
      (fun e => ne (Subtype.ext (hc'.trans e)))

end Fixture
end OAI.NumberTheory.ShaFiniteness.Jets
