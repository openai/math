module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeEquivalence
import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Literal

/-!
# Wire estimates

Joint proof for both places, including possibly empty registers,
padding and all common scales.

Adapted from
Schanuel.Presentation.LatticeMaps (`wire_arrow` at register scale),
PadicSchanuel.LatticeGeometry.PresentationEstimates (`arrow_origin` for endomorphism arrows).
Also parts adapted from
PeriodBounds.TensorArrays.TagTransfer (operator estimates) and Slate;
OperatorBounds Valid;
Schanuel.Presentation.ColumnCost, Schanuel.Shear.Cell, Schanuel.Window.Coordinates.
See these sources, AtomicWire etc. for further credits.
-/

public section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel
open TensorArrays Filter Matrix
open scoped Classical Matrix.Norms.L2Operator

namespace ValuationType.On

variable {f : ValuationType} {X Y : Type} [Fintype X] [Fintype Y]
  {M : Matrix Y X ℂ} {a : ℝ}

lemma transpose (h : f.On M a) : f.On Mᵀ a := by
  cases f
  · exact Op.transpose h
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.transpose h

lemma smul (h : f.On M a) (c : ℂ) : f.On (c • M) (f.v c * a) := by
  cases f
  · rw [ValuationType.on_arch, norm_smul]
    exact mul_le_mul_of_nonneg_left (ValuationType.on_arch.mp h) (norm_nonneg _)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.smul h c

lemma codiag [DecidableEq Y] (h : f.On M 1) :
    f.On (fromCols M (1 : Matrix Y Y ℂ)) (Real.sqrt 2) := by
  cases f
  · rw [ValuationType.on_arch, Real.le_sqrt (norm_nonneg _) (by norm_num),
      ← Spectrum.norm_gram, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows, Matrix.one_mul,
      conjTranspose_one]
    refine (norm_add_le ..).trans ?_
    rw [Spectrum.norm_gram]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (ValuationType.on_arch.mp h) 2)
      Matrix.l2_opNorm_one_le).trans (by norm_num)
  · refine On.mono (a := 1) ⟨zero_le_one, ?_⟩ (by norm_num)
    rintro i (j|j)
    · exact h.2 _ _
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.one.2 _ _

end ValuationType.On

namespace AtomicWire

variable {X Y : Type} [Fintype X] [Fintype Y] {y : ℝ} {g : Gen X} {h : Gen Y}

omit [Fintype X] in
lemma gram [DecidableEq X] (hg : AtomicWire y g) : g.mat * g.matᵀ = 1 := by
  obtain ⟨p,i,e⟩ := hg.coords
  rw [e, mul_probe]
  exact submatrix_one p i

lemma op (hg : AtomicWire y g) (f : ValuationType) : f.On g.mat 1 := by
  obtain ⟨p,i,e⟩ := hg.coords
  rw [e]
  cases f
  · exact probe_op i
  · exact probe_opₚ _

lemma transfer (hg : AtomicWire y g) (hh : AtomicWire y h)
    {f : ValuationType} {M : Matrix Y X ℂ} {a : ℝ} (hm : f.On M a) :
    ∃ E, M * g.mat = h.mat * E ∧ f.On Eᵀ a ∧
      (InMat f.K M → InMat f.K E) := by
  refine ⟨_, ?_, ?_, fun k =>
    (hh.field _).transpose.mul (k.mul (hg.field _))⟩
  · rw [← Matrix.mul_assoc, hh.gram, Matrix.one_mul]
  · simpa using ((hh.op f).transpose.mul (hm.mul (hg.op f))).transpose

open Tensor

private lemma point {S Z : Type} (L : Layout S Z) (s : S)
    (h : L.supp ⊆ {s}) : L = .atom s Z := by
  ext t x y
  change _ ↔ (t = s → x = y)
  by_cases e : t = s
  · subst t
    refine ⟨fun r _ => L.separate fun t => ?_, fun h => h rfl ▸ L.refl s _⟩
    by_cases e : t = s
    · exact e.symm ▸ r
    · exact L.rel_of_notMem (fun a => e (h a)) x y
  · exact iff_of_true (L.rel_of_notMem (fun a => e (h a)) x y)
      (fun a => (e a).elim)

lemma stack {I : Type} {X : I → Type} {g : ∀ i, Gen (X i)}
    (hg : ∀ i, AtomicWire y (g i)) {s : Stamp (fun i => (g i).portLayout)}
    (hs : s.AllAt {y}) : AtomicWire y (s.stack g) where
  atomic := point s.portLayout.net _ (by simpa using hs.supp)
  coords := by
    choose p hp ep using fun i => (hg i).coords
    refine ⟨fun z => s.ink z.1 (p _ z.2), ?_, ?_⟩
    · rintro ⟨i,x⟩ ⟨j,z⟩ e
      obtain rfl := s.sector e
      obtain rfl := hp i (s.injective _ e)
      rfl
    · apply Matrix.ext_of_mulVec_single
      intro j
      rw [probe_mulVec]
      ext ⟨i,x⟩
      rw [Stamp.stack_eval, ep i, probe_mulVec]
      rfl

private lemma onSite (f : ValuationType) (y : ℝ) : OnSite f y where
  transfer _ _ _ _ _ _ hg hh _ _ := transfer hg hh
  split I _ V g hg := ⟨Stamp.exists_allAt _ _ (by simp) (fun i => by
      rw [(hg i).atomic, Finset.coe_singleton]; exact Layout.supp_atom ..),
    fun _ => stack hg⟩
  pair _ _ _ _ _ _ _ hG hh M t hm c hc := by
    have u : f.On (c • M) 1 :=
      (hm.smul _).mono ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]))
    obtain ⟨_,e,u,k⟩ := transfer hG hh u.codiag
    exact ⟨_,e,u,fun hm hc => k ((hm.csmul hc).cols .one)⟩
  scale t δ hδ := by
    have e := sub_lt_self t hδ
    cases f with
    | arch =>
      refine ⟨Real.exp t,trivial, ?_⟩
      have u : ValuationType.arch.v (Real.exp t) = Real.exp t :=
        Complex.norm_of_nonneg (Real.exp_pos _).le
      exact ⟨(Real.exp_le_exp.mpr e.le).trans_eq u.symm, u.le, fun _ => rfl⟩
    | frost b =>
      obtain ⟨_,k,l,h⟩ := (ValuationType.frost b).round _ _ e
      exact ⟨_,k,l,h,by simp⟩
  isometry hf X Y _ _ _ M hm := by
    subst f
    have h := ValuationType.on_arch.mpr (Spectrum.norm_le_one (U := Mᴴ)
      (by simpa using hm))
    exact ⟨by simpa using! Op.conjTranspose h, h⟩

end AtomicWire

variable {ι : Type}

lemma ValuedScale.Tariff.of_on {m : ValuedScale ι} {X Y : Frame ι} {M : Mats Y X} {r : ℝ}
    (h : ∀ᶠ i in m.U, m.fire.On (M i) (Real.exp (r / m.t i))) :
    m.Tariff M r :=
  fun _ hr => h.mono fun i hi => hi.mono (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right hr.le (m.t_pos i).le))

namespace AtomicWire

variable [Hot] (C : PriceSystem ι) {X Y : Frame ι} {d : Bulk ι} {y : ι → ℝ}
    {M : Mats Y X}

private lemma send (dx : C.Width d X) (dy : C.Width d Y) (hy : C.Site y)
    {g : ∀ i, Gen (X i)} {h : ∀ i, Gen (Y i)}
    (hg : ∀ i, AtomicWire (y i) (g i)) (hh : ∀ i, AtomicWire (y i) (h i))
    {r : ℝ} (hm : C.Tariff M r) :
    ((briq dx hy hg).scroll.lat C).Arrow (shift ((briq dy hy hh).scroll.lat C) r) M := by
  refine Scroll.arrow_speckle C _ _ fun s hr =>
    ⟨_, C.polyn_one, (hm s hr).mono fun i hi => ?_⟩
  obtain ⟨E,e,o,-⟩ := transfer (hg i) (hh i) hi
  refine ⟨E, Speckle.single ⟨?_, ?_⟩, ?_⟩
  · change ((h i).portLayout.net.prod (g i).portLayout.net).Pure _
    rw [(hh i).atomic, (hg i).atomic]
    apply Tensor.Layout.At.pure (s := y i)
    exact fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))
  · simpa using! o.transpose
  · change (g i).pp.Action (h i).pp _ _
    intro v x hx
    rw [PP.sol_pp] at hx ⊢
    rw [mulVec_mulVec, ← e, ← mulVec_mulVec, hx]

lemma arrow (dx : C.Width d X) (dy : C.Width d Y) (hy : C.Site y) {r : ℝ}
    (h : C.Tariff M r) :
    (C.wireLat dx hy).Arrow (shift (C.wireLat dy hy) r) M :=
  send C dx dy hy _ _ h

lemma tight (dx : C.Width d X) (dy : C.Width d Y) (hy : C.Site y)
    (h : AdmissibleGate.Tight C.mood M) :
    (C.wireLat dx hy).Arrow (C.wireLat dy hy) M := by
  simpa using arrow C dx dy hy (r := 0) h

lemma any (dx : C.Width d X) (hy : C.Site y)
    {g : ∀ i, Gen (X i)} (hg : ∀ i, AtomicWire (y i) (g i)) :
    (briq dx hy hg).scroll.lat C = C.wireLat dx hy := by
  have t : C.Tariff (X := X) (Y := X) 1 0 :=
    AdmissibleGate.Tight.of_on (.of_forall fun _ => .one)
  apply le_antisymm
  · simpa using! send C dx dx hy hg (fun i => of_bare _) t
  · simpa using! send C dx dx hy (fun i => of_bare _) hg t

private lemma tally_bare (o : Wheel) (Z : Type) [Fintype Z] (t : ℝ) :
    o.tally (bare t Z).pp = 0 := by
  rcases isEmpty_or_nonempty Z with e|e
  · cases o using Wheel.split
    · exact Totals.empty _ _
    · exact ValuedVolumeLaws.empty _ _
  · rw [bare_wire]
    cases o using Wheel.split
    · exact Totals.wire ..
    · exact ValuedVolumeLaws.wire ..

lemma vol_wireLat (dx : C.Width d X) (hy : C.Site y) : vol (C.wireLat dx hy) = 0 := by
  rw [PriceSystem.wireLat, Scroll.vol_lat]
  change OAI.Analysis.trim C.U (fun i => (C.wheel i).tally (bare _ (X i)).pp / d i) = 0
  simp [tally_bare]

omit [Hot] in
lemma good (dx : C.Width d X) (hy : C.Site y) : (C.wireLat dx hy).Good := by
  apply Scroll.Good.lat
  refine BoundedGenerator.good_scroll _ C.polyn_one dx ?_
  intro i
  change Carded (bare _ _) _ (X.dim i)
  rcases isEmpty_or_nonempty (X i) with e|e
  · simp only [Frame.dim, Fintype.card_eq_zero, Nat.cast_zero]
    exact .void _
  · rw [bare_wire]
    exact .wire ..

omit [Hot] in
lemma wireLat (X : Reg ι) (hy : C.Site y) :
    C.wireLat (cap_dim C.U X) hy = (Scroll.wire C.mood X y hy).lat C := by
  rw [PriceSystem.wireLat]
  congr 1
  ext i
  exact congrArg Gen.pp bare_wire

private lemma laws (y : ι → ℝ) (hy : C.Site y) : Laws C y hy where
  price _ _ dx := ⟨good C dx hy, vol_wireLat C dx hy⟩
  any _ _ dx _ := any C dx hy
  tariff _ _ _ _ := ⟨ValuedScale.Tariff.of_on, AdmissibleGate.Tight.of_on⟩
  arrow _ _ _ dx dy _ _ := arrow C dx dy hy
  retract _ _ _ dx dy _ _ h hi hp := by
    have i := tight C dx dy hy hi
    have p := tight C dy dx hy hp
    exact ⟨⟨fun j => .of_right (h j), AmbientLattice.push_eq_of_inverse h p i⟩,
      ⟨fun j => .of_left (h j), AmbientLattice.pull_eq_of_inverse h i p⟩⟩
  wire X := wireLat C X hy

lemma wireLat_rescale {e : Bulk ι} (dx : C.Width d X) (ex : C.Width e X)
    (hy : C.Site y) (p : C.Fits d e) :
    (C.wireLat dx hy).rescale p = C.wireLat ex hy := by
  rw [PriceSystem.wireLat, ← Scroll.lat_rescale]
  rfl

omit [Hot] in
lemma origin (X : Reg ι) : C.originLat (cap_dim C.U X) = zeroPt C X :=
  wireLat C X C.site_zero

lemma zeroPt_arrow (X Y : Reg ι) (p : C.Fits X.bulk Y.bulk)
    {M : Mats Y.toFrame X} {r : ℝ} (h : C.Tariff M r) :
    ((zeroPt C X).rescale p).Arrow (shift (zeroPt C Y) r) M := by
  have dx : C.Width Y.bulk X := Cap.fits_iff.mpr p
  rw [← origin, ← origin, PriceSystem.originLat, wireLat_rescale C _ dx]
  exact arrow C dx _ _ h

end AtomicWire

theorem AtomicWireTheory.of_prerequisites [Hot] : AtomicWireTheory :=
  ⟨AtomicWire.onSite, inferInstance, fun _ => AtomicWire.laws⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
