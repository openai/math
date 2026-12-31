module

public import OAI.NumberTheory.Langlands.Speed
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel.Score
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Soundness of acceleration
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel

open scoped Ac
open DG _root_.CategoryTheory Filter Topology BUP

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)]
variable [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {s : Format} {b : Base (U.ranked A).cat}

variable {x : Station b s} {d : ∀ i, Device (A i) s (C i).triCat}
variable {a : Accel x K d} {ψ : ∀ i, (C i).triCat → ℝ}

local notation "P" => U.ranked A

namespace Circuit

variable [BUP.Law] [U.CI] (c : Circuit a ψ)

include c

omit [BUP.Law] [U.CI] in
lemma signal (Y : b.cat) (X : K.pre.Obj) (g : a.acc.untri.obj Y ≅ K.ob X) :
    Tendsto (fun i => len _ ((d i).engine.box.sample (X.val i))) U.f
      (𝓝 (len _ ((x.grid.eval s.box).sample Y))) := by
  erw [← c.good.loc.len_eq,
    (len _).iso ((a.square.app (b.cat.pack Y)).trans (a.box.onIso (pack g)))]
  exact U.ranked_transfers _ (a.box.raw X)

lemma loss (Y : b.cat) (X : K.pre.Obj) (g : a.acc.untri.obj Y ≅ K.ob X) :
    Tendsto (fun i => (d i).engine.loss (X.val i)) U.f (𝓝 (x.loss Y)) := by
  unfold Engine.loss Station.loss
  apply tendsto_finsetSum
  intro j _
  let k := (j : ℤ) + 1
  have := c.good.fits.valid.pre_stable
  let Y' := b.cat.shift Y k
  let X' := K.pre.triCat.shift X k
  let g' : a.acc.untri.obj Y' ≅ K.ob X' :=
    (c.good.display.exact.shift Y k).some ≪≫
      (TriCat.shift_iso g k).some ≪≫ (K.q.exact.shift X k).some.symm
  exact (c.signal Y' X' g').congr fun i =>
    (len _).iso ((d i).engine.box.sampleIso ((K.eval i).exact.shift X k).some)

namespace Live

variable {c} (l : c.Live)

omit [BUP.Law] [U.CI] in
lemma rank (Y : b.cat) (X : K.pre.Obj) (g : a.acc.untri.obj Y ≅ K.ob X) :
    Tendsto (fun i => (len _).rk ((c.f i).d.app ((C i).triCat.pack (X.val i)))) U.f
      (𝓝 ((len _).rk (l.delta.app (b.cat.pack Y)))) := by
  rw [← (len c.q.cat).rk_seq_monic _ (l.mu.onIso (pack g)).hom_monic, l.square,
    (len c.q.cat).rk_epic_seq (c.spot (pack g)).hom_epic]
  exact (U.ranked_transfers _).rk (c.box.raw X) (l.mu.raw X) _

omit c [Serre.Available] [BUP.Law] in
private lemma iff_le {D : Ac} [Abel D] [Measured D] {X Y : D}
    (f : Mor X Y) (a) :
    len D f.range.quot ≤ a ↔ len D Y ≤ (len D).rk f + a := by
  rw [← (len D).sb_add_quot f.range, Length.rk, add_le_add_iff_left]

lemma defect {Y} (hy : x.price.Icc (-1/8) (1/8) Y) :
    len _ (l.delta.app (b.cat.pack Y)).range.quot ≤ x.loss Y := by
  obtain ⟨X, ⟨g⟩, hx⟩ := c.window hy
  exact (iff_le ..).mpr (le_of_tendsto_of_tendsto'
    (l.observe Y X g) ((l.rank Y X g).add (c.loss Y X g))
      (fun i => (iff_le ..).mp ((c.sound i).defect (hx i))))

lemma sound {χ : b.cat → ℝ} (h : a.Receives χ ψ) : l.run.Sound χ where
  charge := c.charge h
  charge_bound := c.bound h
  battery := tendsto_nhds_unique (U.ranked_transfers A c.bat)
    (tendsto_const_nhds.congr (fun i => (c.sound i).battery.symm))
  loc := c.good.loc.seq_one c.up_scales
  raw := (P).send_scales c.q _ c.focus
  cohom _ _ _ _ _ t := l.cohom (c.good.display.exact t)
  bound := l.bound
  value := l.value h
  defect := l.defect
  kernel := l.kernel
  amplify := l.amplify _ _

end Live
end Circuit
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel
