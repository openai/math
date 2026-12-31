module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radium
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Tiara
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Silk
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Pattern.Leading
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Blend

/-!
# Comparing the Radium functional with integration on the graph
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E]
  [CourtAPI] [MassAPI R.k]
  [Mosaic.MossVelvetLaw R.p R.k R.n R.E]

lemma readTint_eq (c : S.Center) (p : c.TintPoly) :
    c.readTint p = spot (c.cut p) := by
  obtain ⟨g,h⟩ := Mosaic.MossVelvetLaw.silk (p := R.p) (k := R.k) c.a
  have cut : c.cut p = (c.a.mossOrient R.p R.k).integral
      (c.a.dye R.p R.k (c.a.mossTile R.p R.k) p) := by
    unfold cut
    rw [← h.post, Op.integral_post _ (c.a.velvet_panorama R.k).bproper h.equiv.proper,
      comp_aeval_apply]
    rw [show (fun i => A.pull g (c.leg i)) = _ from funext h.tint]
    rfl
  rw [cut]
  rfl

variable
  [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [ChartChow R.k] [ChernAPI R.k]
  [ReelBase R] [ReelLegend R]
  {c : S.Center} {l : ℕ} (d : c.Radium l)

lemma Radium.cost (p) : d.z p = spot (c.yard p) := by
  apply c.yard_price
  intro p e
  rw [d.read,c.readTint_eq]

variable [FlatAPI R.k] [CycleAPI R.k] {z : c.Quill} {q : c.Ink}

lemma Radium.price (spec : c.Spec z q) (p) : d.z (c.blended q * p) = c.card z p :=
  spec.price (d.cost) p

include d
lemma Radium.complement (spec : c.Spec z q)
    (p) {e} (he : e ≤ c.profile.dim) :
    c.card z (c.tensor p e) = c.readTint (p * q (c.profile.dim - e)) := by
  suffices h : d.z (c.blended q * c.tensor p e) =
      c.readTint (p * q (c.profile.dim - e)) by
    rw [d.price spec] at h
    exact_mod_cast h
  rw [mul_comm, blended, Finset.mul_sum, map_sum]
  have pair i : c.tensor p e * c.tensor (q i) i = c.tensor (p * q i) (e+i) := by
    unfold tensor
    rw [map_mul,mul_mul_mul_comm,← Finset.prod_mul_distrib]
    simp only [← pow_add, Pi.add_apply]
  simp_rw [pair,d.read]
  have add : e + (c.profile.dim - e) = c.profile.dim := funext fun i => Nat.add_sub_of_le (he i)
  have sub : c.profile.dim - e ≤ c.profile.dim := fun _ => Nat.sub_le ..
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_Iic.mpr sub), ite_eq_left add]
  intro i _ hi
  rw [ite_eq_right]
  exact fun h => hi (add_left_cancel (h.trans add.symm))

lemma Tiara.warp (t : c.Tiara z q) :
    t.seer.Warp z.m (t.pattern.form (d.P.form d.B)) 1 := by
  have base : t.pattern.Picks (d.P.form d.B) d.z :=
    fun ls h => d.lead ls (h.trans t.tile)
  have w := Moment.Pattern.warp t.sound (by rw [t.tile]; exact d.tips) base
    (seer := t.seer) (by rw [t.m]; exact t.star.homog)
  have g : t.pattern.g = c.blended q := t.normal
  rwa [g,d.price t.spec,t.star.one,Rat.cast_one,t.m] at w

variable [ChowPointAPI R.k]

lemma Radium.stellar (spec : c.Spec z q) {seer} (star : c.Star z seer)
    {e} (he : e ≤ c.profile.dim) {k}
    (hk : k + ∑ i, e i = z.m) {p} (hp : IsHomogeneous p k) :
    A.pull (c.trim z).ι (aeval c.panels (c.tensor p e -
      c.readTint (p * q (c.profile.dim - e)) • seer.normal X 0)) = 0 := by
  rw [← d.complement spec p he]
  apply star.terminal
  exact hk ▸ c.tensor_homogeneous hp e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
