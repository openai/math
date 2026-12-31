module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.Component
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Split
public import OAI.NumberTheory.Langlands.MeasuredOp
public import OAI.NumberTheory.Langlands.PackOn.Stitch
import OAI.NumberTheory.Langlands.SplitExact

/-!
# Supplies at components of the escaped regime

Component battery packs come e.g. from `Expand.fresh_pack` on the neutrals;
here we check matching and splitting in both orientations.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Expand
open scoped Ac

variable {N G : Ac.{0}} [Abel N] [Measured N] [Tensor G]
  [Abel G] [Measured G]

section
variable {j : AF N G}

/-- A pack containing (up to isomorphism) all batteries from `N` suffices. -/
theorem BatteriesVia.pack (h : BatteriesVia j)
    {S : Store.{0}} {B : ChartBook S} {K : PackOn B G}
    (has : ∀ P, len N P = 1 → ∃ i, Nonempty (IsoA (j P) (K.bat i))) :
    Matches K ∧ Splits K := by
  constructor
  · intro X Y eq
    obtain ⟨P, hp, ⟨m⟩⟩ := h.matching X Y eq
    obtain ⟨i, ⟨e⟩⟩ := has P hp
    exact ⟨i, ⟨(e.tensor (.refl X)).symm.trans (m.trans (e.tensor (.refl Y)))⟩⟩
  · intro X Y f hf
    obtain ⟨P, hp, s, hs⟩ := h.splits f hf
    obtain ⟨i, ⟨e⟩⟩ := has P hp
    refine ⟨i, e.inv ▷ₐ Y ≫ₐ s ≫ₐ e.hom ▷ₐ X, ?_⟩
    rw [Mor.seq_assoc, Mor.seq_assoc, wr_seq_wl, ← wl_seq_wr e.hom f, ← Mor.seq_assoc s,
      hs, Mor.aid_seq, ← wr_seq, IsoA.inv_hom, tMap_aid]

private theorem BatteriesVia.op [Abel N.op] [Abel G.op] [TensorMeasured G]
    (h : BatteriesVia j) : BatteriesVia j.op where
  matching X Y eq := by
    obtain ⟨P, hp, ⟨e⟩⟩ := h.matching X.unop Y.unop eq
    exact ⟨P.op, hp, ⟨e.symm.op⟩⟩
  splits f hf := by
    obtain ⟨P, hp, s, hs⟩ := h.splits _ f.unop.range.proj_epic
    have k := tLeft_exact (j P) (f := f.unop) (g := f.unop.range.proj)
      ⟨f.monic_unop.mpr hf, f.unop.exact_range, f.unop.range.proj_epic⟩
    obtain ⟨r, hr, _⟩ := k.left_of_right_split s hs
    exact ⟨P.op, hp, r.op, hr⟩

end

variable [Tensor N]

/-- Passive structure and battery supply. -/
structure Supply (j : TFun N G) : Prop where
  source : TensorMeasured N ∧ QLinear N ∧ AllLengths N
  target : TensorMeasured G ∧ QLinear G ∧ AllLengths G
  scales : j.Scales 1
  batteries : BatteriesVia j.toAF

theorem Supply.after {j : TFun N G} (h : Supply j) {S : Store.{0}} {B : ChartBook S}
    {K : PackOn B N} (small : K.Small (len N)) (rich : K.Rich (len N)) :
    (K.after j).Small (len G) ∧ Matches (K.after j) ∧ Splits (K.after j) :=
  ⟨fun i => (h.scales.len_eq (K.bat i)).trans (small i), h.batteries.pack fun X hx =>
    let ⟨i, ⟨e⟩⟩ := rich X hx
    ⟨i, ⟨j.iso e⟩⟩⟩

variable {R : Arith} [NeutralTensor R]

/-- Use the neutral category to supply batteries. -/
theorem Component.supply (h : Component R) : Supply R.nGenT where
  source := ⟨inferInstance, inferInstance, h.lengths⟩
  target := ⟨inferInstance, inferInstance,
    ⟨fun r hr => let ⟨P, k⟩ := h.lengths.exists_len r hr; ⟨R.nGen P, k⟩⟩⟩
  scales := ⟨R.exact_nGen, fun _ => (one_mul _).symm, zero_le_one⟩
  batteries := h.batteries

/-- Likewise in opposite orientation. -/
theorem Component.supply_op [Abel R.N.op] [Abel R.G.op]
    (h : Component R) : Supply R.nGenT.op where
  source := ⟨inferInstance, inferInstance, ⟨h.lengths.exists_len⟩⟩
  target := ⟨inferInstance, inferInstance, ⟨h.supply.target.2.2.exists_len⟩⟩
  scales := AF.scales_op_iff.mpr h.supply.scales
  batteries := h.batteries.op

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
