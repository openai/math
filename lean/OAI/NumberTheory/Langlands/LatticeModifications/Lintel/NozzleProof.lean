module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Wet

import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Nozzle bill calculation -/

public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space Wall

section General
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X Y : Space k}

lemma empty_cost [CycleAPI k] [TotalChowAPI k] [FlatAPI k]
    (L : QC.Line X) (s : L.sheaf.Sec) (empty : s.zeroSet = ∅)
    {i : Y ⟶ X} {Z} (h : Carries i Z) :
    eulerAt s i = 0 := by
  have u : s.zeroSet ⊆ Z := by rw [empty]; exact Set.empty_subset _
  rw [eulerAt_eq L.isLine s h u, ← SupMul.wide_single L.isLine s h.closed u,
    SupMul.op_zero empty (SupMul.single s),
    map_zero, ← Op.thenAsₗ_apply, map_zero, LinearMap.zero_apply]

lemma fee_fold [Good Y] [ChernAPI k] {I : Type*} (a : I → Fee Y)
    (i : Y ⟶ X) (L : QC.Line X) {ls ts}
    (h : List.Forall₂ (fun u (t : ℝ) => a u = (-t) • issue (L.pull i)) ls ts)
    (z : CH Y) :
    tax (ls.map a) z =
      ts.prod * chDeg Y (A.cap i ((-c1 L)^ls.length) z) := by
  induction h generalizing z with
  | nil =>
    rw [List.map_nil, tax_nil, List.prod_nil, one_mul, List.length_nil, pow_zero, map_one]
    rfl
  | cons head _ ih =>

    rw [List.map_cons, head, tax_smul, tax_issue, ih, c1_pull, A.cap_pull, Category.id_comp,
      List.prod_cons, List.length_cons, pow_succ, mul_neg, map_neg, map_mul,
      LinearMap.neg_apply, map_neg, Rat.cast_neg, mul_neg, smul_eq_mul, neg_mul, mul_assoc]
    rfl

end General

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} {p : Pocket O c}
  {M : Farm O} {f : M.space ⟶ O.space} {B : Booth M p}
  {y : O.space (baseAlg R.k)}

lemma Booth.Fit.stretch (h : B.Fit f) (hp : p.Fit y) (fiber : PerfectQP B.F)
    {s u t} (st : Stretch M f s y u t) :
    B.bill u = (-t) • issue ((B.cloth s).pull B.site) := by
  have e : B.bill (u + t • GD.linePull M.gdSp s.cl) = 0 :=
    st B.spec fiber (by rw [← Category.assoc, h.comm, Category.assoc, h.site_parent hp])
  have g : B.bill (GD.linePull M.gdSp s.cl) = issue ((B.cloth s).pull B.site) := by
    rw [← s.cl_pull]
    unfold bill Cup.Stroke.cl
    rw [LinearMap.comp_apply, RealCoeff.map_of, EPic.forget_cls]
    change send _ (issue _) = _
    rw [send_issue]
    exact congrArg (fun v => issue (s.L.val.pull v)) h.comm
  rw [map_add, map_smul, g] at e
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left e

lemma tape_prod {ι : Type} [Fintype ι] (N : Option ι → ℕ) :
    ((((Water.tape ι).map N).prod : ℚ) : ℝ) = ∏ i, (N i : ℝ) := by
  simp [Water.tape]

variable [ChartDimAPI R.k] [MeadowQP R.toGround] [ChowBM R.k] [Biv (Space R.k)]
  [Orientation R.k] [R.Basis] [FlatAPI R.k] [QPFlatAPI R.k] [CycleAPI R.k]
  [ChartChow R.k] [Good (pt R.k)] [ChowPointAPI R.k]
  [EulerAPI R.k] [CarrierAPI R.k] [ECyAPI R.k] [EulerOnAPI R.k] [ChernAPI R.k]
  [Well.Inputs R.k] [Slick R.k] [RunAPI S]

theorem nozzle : NozzleAPI S where
  local_bill := by
    intro O _ M f m n hf x c hc ho y s hs ls q θ hr
    obtain ⟨p, B, hp, sh, loc, h, _, _, _, rfl⟩ := hr
    have t := hp.tChart.domain
    have b := h.pqp hp hf
    have i : ClosedImm (here p.site) := by
      have := t.qcSepScheme
      exact .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated
    constructor
    · intro dry
      have z : (B.well s).zeroSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hz => by
        have w := h.parent hp (loc.support hz)
        erw [QC.Sec.zeroSet_pull] at hz
        exact dry ⟨_, hz, w⟩
      have e : B.stamp s = 0 :=
        empty_cost (B.cloth s) (B.well s) z (i.base h.at_site).carries
      rw [Booth.charge, e, Op.eval, Op.zero_act, LinearMap.zero_apply, map_zero]

    intro hn hl iso fl N wet ts tsOk
    have fiber : PerfectQP B.F :=
      b.rep t.charted _ h.at_site.flip (PerfectQP.pt R.p)
    obtain ⟨d, g, push⟩ := h.rushing hc ho hf hp (hl ▸ sh) hn iso fl
    have n : (Water.tape S.Rung).length = S.dim + 1 := by
      simp [Water.tape, S.card_rung]
    have k : BProper B.proj := (hf.proper.base h.pb).bproper b.charted t.charted
    have c := hp.water_centered
    have u := c.bill (fun _ => by simp [Water.tape])
      (List.ne_nil_of_length_pos (by rw [n]; omega)) t b k B.site h.at_site.flip
      d.dim d.op d.hit g (c := ptClass _) push (B.cloth s) (B.well s)
      (Booth.well_generic hs) loc.support N wet.pos
      (Booth.wet_agree hp h c.range hs loc wet)
    rw [n, Nat.add_sub_cancel] at u
    rw [Booth.charge, fee_fold B.bill B.site (B.cloth s)
      (tsOk.imp (fun _ _ st => h.stretch hp fiber st)),
      hl, chDeg, LinearMap.comp_apply]
    erw [u, map_smul, ptDeg_ptClass, smul_eq_mul, mul_one, tape_prod]

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
