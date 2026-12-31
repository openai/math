module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel.Current
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.UltraCut
import OAI.NumberTheory.Langlands.BUP.UltraEvent
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.UltraFunctional
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Bounds for acceleration
-/

public section

namespace OAI.NumberTheory.Langlands.BUP

open DG _root_.CategoryTheory Filter

variable {I : Type} {U : UFrame I} [U.CI] {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C} {P : Prices C} [Law]

lemma MatchesNow.window (m : K.MatchesNow P) {X : K.cat.triCat} {a b d : ℝ}
    (h : (K.nowPrice P m.priced).Ioc a b X) (l : b < d) :
    ∃ y, Nonempty (K.ob y ≅ X) ∧ ∀ i, (P i).Ioc a d (y.1 i) := by
  obtain ⟨x, ⟨e⟩⟩ := m.valid.exists_rep X
  let R := K.nowPrice P m.priced
  have al := m.aligned_now x
  have au := al.upper (fun _ => a)
  have hh := (m.high ..).mp (R.high_iso h.1 e.symm)
  have hl := (m.low ..).mp (R.low_iso h.2 e.symm)
  have kill (y : K.pre.Obj) (hy : (series U P).Neg y.1) : Limits.IsZero (K.ob y) :=
    m.valid.verdier.isZero_iff.mpr ((m.neg y.2).mpr hy)
  have t : K.cat.triCat.ext (K.ob (m.run au)) (K.ob x) (K.ob (m.run (al.lower fun _ => a))) :=
    m.triangle (Eventually.of_forall fun i => ((P i).cut ..).ext)
  have t' : K.cat.triCat.ext (K.ob (m.run (au.upper fun _ => d))) (K.ob (m.run au))
      (K.ob (m.run (au.lower fun _ => d))) :=
    m.triangle (Eventually.of_forall fun i => ((P i).cut ..).ext)
  obtain ⟨u⟩ := t.iso₁ (kill _ (al.neg_lower tendsto_const_nhds hh))
  obtain ⟨v⟩ := t'.iso₂
    (kill _ (au.neg_upper_of_lt tendsto_const_nhds (al.low_upper hl _) l))
  exact ⟨_, ⟨v.symm ≪≫ u ≪≫ e⟩, fun i => (P i).piece_ioc ..⟩

end OAI.NumberTheory.Langlands.BUP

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

lemma live : Nonempty c.Live := by
  let m := c.good.fits
  let R := K.nowPrice (fun i => (d i).price) m.priced
  have mass (X) : Tendsto (fun i => 4 * (d i).price.mass (X.val i)) U.f
      (𝓝 (4 * R.mass (K.ob X))) :=
    (m.mass_limit (m.aligned_now X)).const_mul _
  have ok (X : K.pre.Obj) : c.q.ok (fun i => (c.f i).mu.sample (X.val i)) :=
    ⟨_, (mass X).eventually_le_const (lt_add_one _) |>.mono
      (fun i b => ((c.sound i).bound _).trans b)⟩
  have zero (X) (z : Limits.IsZero (K.ob X)) : IsZeroA (c.q.obj _ (ok X)) := by
    apply len_faithful c.q.cat
    refine le_antisymm ?_ ((len _).nonneg _)
    have t := mass X
    rw [R.mass_of_isZero z, mul_zero] at t
    exact le_of_tendsto_of_tendsto' (U.ranked_transfers _ _) t (fun i => (c.sound i).bound _)
  obtain ⟨mu, co⟩ := m.valid.gather (fun i => (c.sound i).cohom) ok zero
  obtain ⟨t, ht⟩ := m.valid.carries c.box mu (fun i => (c.f i).d)
  exact ⟨⟨mu, co, t, ht⟩⟩

lemma mass (Y : b.cat) (X : K.pre.Obj) (g : a.acc.untri.obj Y ≅ K.ob X) :
    Tendsto (fun i => (d i).price.mass (X.val i)) U.f (𝓝 (x.price.mass Y)) := by
  rw [← c.good.display.mass, Price.mass_iso _ g]
  exact c.good.fits.mass_limit (c.good.fits.aligned_now X)

lemma window {Y : b.cat} (h : x.price.Icc (-1/8) (1/8) Y) :
    ∃ X, Nonempty (a.acc.untri.obj Y ≅ K.ob X) ∧
      ∀ i, (d i).price.Icc (-1/5) (1/5) (X.val i) := by
  have t : x.price.High (-1/5) Y := h.1 (by norm_num)
  obtain ⟨X, ⟨g⟩, hx⟩ := c.good.fits.window
    ⟨c.good.display.high_iff.mpr t, c.good.display.low_iff.mpr h.2⟩
    (show (1/8 : ℝ) < 1/5 by norm_num)
  exact ⟨X, ⟨g.symm⟩, fun i => ⟨(d i).price.high_ge (hx i).1, (hx i).2⟩⟩

variable {χ : b.cat → ℝ}

lemma charge (h : a.Receives χ ψ) : IsCharge χ := by
  rintro X Y Z ⟨f,g,t⟩
  have v := c.good.fits.valid
  have := v.pre_stable
  obtain ⟨x,y,z,_,_,u,w,j,t',-⟩ :=
    v.verdier.toFractions.triangleLift K.q.exact (c.good.display.exact t)
  apply tendsto_nhds_unique (h Y y ⟨w.symm⟩)
  exact ((h X x ⟨u.symm⟩).add (h Z z ⟨j.symm⟩)).congr fun i =>
    ((c.sound i).charge ((K.eval i).exact t').ext).symm

lemma bound (h : a.Receives χ ψ) (Y) :
    |χ Y| ≤ 4 * x.price.mass Y := by
  obtain ⟨X, ⟨g⟩⟩ := c.good.fits.valid.exists_rep (a.acc.untri.obj Y)
  exact le_of_tendsto_of_tendsto' (h Y X ⟨g.symm⟩).abs
    ((c.mass Y X g.symm).const_mul _) fun i => (c.sound i).charge_bound _

omit c in

@[expose] def pack {Y : b.cat} {X : K.pre.Obj}
    (g : a.acc.untri.obj Y ≅ K.ob X) :
    IsoA (a.acc (b.cat.pack Y)) (K.cat.triCat.pack (K.ob X)) :=
  ⟨g.hom, g.inv, g.hom_inv_id, g.inv_hom_id⟩

namespace Live

variable {c} (l : c.Live)

omit [BUP.Law] [U.CI] in
lemma observe (Y : b.cat) (X : K.pre.Obj) (g : a.acc.untri.obj Y ≅ K.ob X) :
    Tendsto (fun i => len _ ((c.f i).mu.sample (X.val i))) U.f
      (𝓝 (len c.q.cat (l.mu.get (a.acc.sample Y)))) := by
  rw [(len c.q.cat).iso (l.mu.onIso (pack g))]
  exact U.ranked_transfers _ (l.mu.raw X)

lemma bound (Y) :
    len c.q.cat (l.mu.get (a.acc.sample Y)) ≤ 4 * x.price.mass Y := by
  obtain ⟨X, ⟨g⟩⟩ := c.good.fits.valid.exists_rep (a.acc.untri.obj Y)
  exact le_of_tendsto_of_tendsto' (l.observe Y X g.symm)
    ((c.mass Y X g.symm).const_mul _) fun i => (c.sound i).bound _

lemma value (h : a.Receives χ ψ) {Y} (hy : x.price.Icc (-1/8) (1/8) Y) :
    χ Y = len c.q.cat (l.mu.get (a.acc.sample Y)) := by
  obtain ⟨X, ⟨g⟩, hx⟩ := c.window hy
  exact tendsto_nhds_unique ((h Y X ⟨g⟩).congr (fun i => (c.sound i).value (hx i))) (l.observe Y X g)

end Live
end Circuit
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel
