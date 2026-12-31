module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Mix
public import OAI.NumberTheory.Langlands.AG.Slick
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Rotation
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.AG.ECy.Push
public import OAI.NumberTheory.Langlands.AG.ECy.Cap

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem

/-! ## Vase -/

@[expose] public noncomputable section

open AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H)

open Bill

abbrev atrium :=
  (R.line ×ₛ billow p.center) ×ₛ R.meadow σ

def ogle : p.atrium ⟶ (R.line ×ₛ S.atlas O.level) ×ₛ R.meadow σ :=
  prod.map (prod.map (𝟙 _) (billowAtlas p.center)) (𝟙 _)

def via : p.X ⟶ p.atrium :=
  prod.lift (prod.lift (p.enter ≫ Y.t) (ofPoint p.mast)) (p.enter ≫ Y.vec)

lemma ogle_open : OpenImm p.ogle :=
  prod_open (prod_open (OpenImm.of_isIso _) (billow_open _)) (OpenImm.of_isIso _)

lemma via_ogle : p.via ≫ p.ogle = p.enter ≫ Y.vRaw := by
  ext A x
  exact Prod.ext (Prod.ext rfl (congrArg (fun f => f.app x) p.data.symm)) rfl

def label :
    Bulb.I (S.Wing O.level) (Fin d) ≃ (Unit ⊕ S.Rung ⊕ S.Wing O.level) ⊕ σ where
  toFun
    | none => .inl (.inl ())
    | some (.inl i) => .inl (.inr (.inr i))
    | some (.inr i) => Sum.elim (fun j => .inl (.inr (.inl j))) .inr (p.e i)
  invFun
    | .inl (.inl _) => none
    | .inl (.inr (.inr i)) => some (.inl i)
    | .inl (.inr (.inl i)) => some (.inr (p.e.symm (.inl i)))
    | .inr i => some (.inr (p.e.symm (.inr i)))
  left_inv := by
    rintro (_|(i|i))
    · rfl
    · rfl
    · obtain ⟨j,rfl⟩ := p.e.symm.surjective i
      cases j <;> simp
  right_inv := by
    rintro ((u|(i|i))|i)
    · rfl
    · simp
    · rfl
    · simp

def display : p.atrium ⟶ R.meadow (Bulb.I (S.Wing O.level) (Fin d)) :=
  pack p.label (pack (.refl _) (Deck.oneChart R) (scan p.center)) (𝟙 _)

omit [NeZero O.level] in
lemma one_iso (R : Roster) : IsIso (Deck.oneChart R) :=
  ⟨⟨fun v => v (), fun _ _ => rfl⟩,rfl,rfl⟩

lemma display_open : OpenImm p.display := by
  have := one_iso R
  exact pack_open _
    (pack_open _ (OpenImm.of_isIso _) (scan_open _)) (OpenImm.of_isIso _)

lemma via_flat : (p.via ≫ p.display) ≫ R.meadowFlat _ = p.raw.raw := by
  ext A f
  change p.face.A ⟶ A at f
  erw [comp_app, Ground.meadowFlat_app]
  refine Prod.ext rfl ?_
  funext k
  rcases k with (_|(i|i))
  · exact (p.t_eval f).symm
  · exact (p.w_eval f i).symm
  change _ = f (p.raw.z i)
  rw [z_eval]
  change core.proj R.p _ (Sum.elim _ _ (Sum.elim _ _ (p.e i))) = _
  cases p.e i <;> rfl

variable [ChartDimAPI R.k]

lemma etale_via (hy : Y.Firm d) : Etale (p.j ≫ p.via) := by
  have h := hy.raw _ p.chart_open.etale (p.range_openEnter hy)
  apply ChartedAPI.etale_of_comp _ p.ogle_open.etale
  rw [Category.assoc,p.via_ogle]
  exact h

def vase (hy : Y.Firm d) (h : p.Wick) : Bulb.Geometry p.raw where
  perfect := p.face.chart.domain
  centered := h.centered
  U := p.U
  j := p.j
  opened := p.open_j
  complement := p.complement
  dense := p.dense_j hy
  chart := (p.j ≫ p.via) ≫ p.display
  coords := congrArg (p.j ≫ ·) p.via_flat
  etale := ChartedAPI.etale_comp (p.etale_via hy) p.display_open.etale
  Y := p.Z
  special := (p.chart_sp hy).domain
  i := p.i
  closed := p.closed_i hy
  range := p.range_i hy
  y := p.hereZ
  lift := p.here_i
  iso := p.iso hy h

end

/-! ## DisplayOp -/

public section

open AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [R.toGround.Basis] [AngleLaw R] [FlatAPI R.k]

open Bill

omit [FlatAPI R.k] in
lemma targets [Fintype σ] :
    BRep (toPt R.line) ∧ BRep (toPt (R.line ×ₛ S.atlas O.level)) ∧
      BRep (toPt ((R.line ×ₛ S.atlas O.level) ×ₛ R.meadow σ)) := by
  have l : BRep (toPt R.line) := by
    have := one_iso R
    exact (BRep.iso (Deck.oneChart R)).comp (R.meadow_strong Unit).rep
  have m : BRep (toPt (R.line ×ₛ S.atlas O.level)) :=
    ((AngleLaw.atlas S O.level).rep.base (prod.isPullback ..).flip).comp l
  exact ⟨l, m, ((R.meadow_strong σ).rep.base (prod.isPullback ..).flip).comp m⟩

variable [Fintype σ] [FlatCyclesAPI R.k] [ChowPointAPI R.k]

lemma display_op :
    R.chartOp _ p.display = (Deck.deckOp S O.level σ).chain (flatOp p.ogle) := by
  have := one_iso R
  have h₁ := OpenImm.of_isIso (Deck.oneChart R)
  have h₂ := scan_open p.center
  have h₃ := OpenImm.of_isIso (𝟙 (R.meadow σ))
  have h₄ := OpenImm.of_isIso (𝟙 R.line)
  have h₅ := billow_open p.center
  obtain ⟨l,m,_⟩ := targets (O := O) (σ := σ)
  have a := (AngleLaw.atlas S O.level).rep
  have b := (R.meadow_strong σ).rep
  have vo : R.chartOp _ (scan p.center) =
      (S.atlasOp _).chain (flatOp (billowAtlas p.center)) := by
    rw [AngleLaw.reeds p.center, ← chart_flat (reeds_open p.center).bsmooth.flat h₅.bsmooth.flat]
    exact finish_scan _
  rw [display, chart_pack _ (pack_open _ h₁ h₂) h₃, chart_pack _ h₁ h₂, chart_id, vo,
    Deck.deckOp, ogle, box_prod _ _ m b (prod_open h₄ h₅) h₃,
    chain_id _ b, box_prod _ _ l a h₄ h₅, chain_id _ l]

variable [ChartDimAPI R.k] [ChartChow R.k] [Slick R.k] [MeadowQP R.toGround]

lemma flow_op (hy : Y.Firm d) :
    R.chartOp _ ((p.j ≫ p.via) ≫ p.display) =
      (Deck.deckOp S O.level σ).chain (flatOp (p.openEnter ≫ Y.vRaw)) := by
  have t := targets (O := O) (σ := σ)
  have ha := (MeadowQP.pqp _).openImm p.display_open
  have v := (Slick.et_bsmooth p.chart_open.domain ha (p.etale_via hy)).flat
  rw [chart_flat p.display_open.bsmooth.flat v, p.display_op,
    chain_flat _ t.2.2 p.ogle_open.bsmooth.flat v, Category.assoc, p.via_ogle]
  rfl

end

/-! ## Lands -/

@[expose] public noncomputable section

open AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H)

local notation "N" => S.overhead O.level + d

lemma special_bound [ChartDimAPI R.k] (hy : Y.Firm d) : DimLE Y.special.space (N) := by
  rw [← O.count_eq]
  have := hy.sp.quasiSober
  exact hy.pure_sp.dim_le

lemma pane_sel (hy : Y.Firm d) (a : p.Z.Pt) :
    ptMap p.i a ∈ p.raw.sel ↔ ptMap p.sp a ∈ s.set := by
  change ptMap p.enter _ ∈ ptMap Y.spIncl '' s.set ↔ _
  rw [← ptMap_comp, ← p.square.w, ptMap_comp]
  exact (hy.closed.pt.injective.mem_set_image)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k]

def pane (z : ECy s.space (S.overhead O.level + d)) : CH p.Z :=
  ECy.eval p.sp (ECy.push s.inc z)

variable [ChartDimAPI R.k] [ECyAPI R.k]
  [FlatAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]

lemma pane_fall [CycleAPI R.k] [Good (Spec p.raw.R)] (hy : Y.Firm d) (θ : ECy Y.space (N + 1)) :
    ECy.eval p.sp (Y.fall θ (N)) = (eulerAt p.raw.ts p.i).eval (ECy.eval p.enter θ) := by
  have hip := PQPProper.of_closedImm hy.sp hy.charted hy.closed
  have hc := hy.closed.carries
  rw [hy.range] at hc
  have hd := eulerAt_degree (QC.unit_isLine _) Y.timeSec hc le_rfl
  have : Good (Spec p.face.A) := ‹Good (Spec p.raw.R)›
  rw [Deck.fall, ECy.eval_cap hy.charted hy.sp hip.rep (special_bound hy)
    (by simpa only [add_sub_cancel_left, Nat.cast_one] using hd) p.face.chart p.square,
    p.ts_eq]
  erw [← eulerAt_base (QC.unit_isLine _) Y.timeSec hc le_rfl p.square, Op.base_eval]
  rfl

variable [Fintype σ] [Good (pt R.k)] [Slick R.k] [MeadowQP R.toGround]
  [R.toGround.Basis] [AngleLaw R] [FlatCyclesAPI R.k] [ChowPointAPI R.k]

lemma lands (hy : Y.Firm d) (h : p.Wick) {z : ECy s.space (N)}
    (hz : Y.Wet s z) :
    ∃ a, (p.vase hy h).Lands a (p.pane z) := by
  obtain ⟨θ,hf,hl⟩ := hz
  have n : (Nat.card (Bulb.J (S.Wing O.level) (Fin d)) : ℤ) = N := by
    rw [Bulb.J, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Nat.cast_add, S.overhead_eq]
  have m : (Nat.card (Bulb.I (S.Wing O.level) (Fin d)) : ℤ) = N + 1 := by
    rw [Bulb.I, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card, Nat.cast_add, Nat.cast_one, n]
  have := ChartChowAPI.good p.face.chart.domain
  have good : Good (Spec p.raw.R) := this
  have b := special_bound hy
  have chart := p.chart_sp hy
  refine ⟨ECy.eval p.enter θ, {
    good := good
    a_grade := ?_
    a_oriented := ?_
    b_grade := ?_
    selected := ?_
    excluded := ?_
  }⟩
  · rw [m]
    exact ECy.eval_grade _ _
  · change (flatOp p.j).eval _ = (R.chartOp _ ((p.j ≫ p.via) ≫ p.display)).eval (ptClass _)
    rw [p.flow_op hy, ← hf _ p.chart_open (p.range_openEnter hy), ← Slick.et_flat]
    exact ECy.compat p.chart_open p.face.chart p.j rfl _
  · rw [n]
    exact ECy.eval_grade p.sp (ECy.push s.inc z)
  · intro a ha hs
    rw [n] at ha
    have eq := (ECy.coeff_eq_on_chart hy.sp b chart a ha).mp
      (hl _ ((p.pane_sel hy a).mp hs) ((chart.hasDim hy.sp _).mpr ha))
    rw [p.pane_fall hy] at eq
    exact eq
  · intro a ha hs
    rw [n] at ha
    have hp := (chart.hasDim hy.sp _).mpr ha
    have hm : ptMap p.sp a ∉ Set.range (ptMap s.inc) :=
      s.range.symm ▸ mt (p.pane_sel hy a).mpr hs
    have cs : Charted s.space := hy.sp.red s.closed.isLocallyClosed
    have ds : DimLE s.space (N) :=
      cs.dimLE_immersion hy.sp (hy.sp.red_immersion s.closed.isLocallyClosed) b
    have ps : PQPProper s.inc := hy.sp.red_proper s.closed
    have e := ECy.coeff_push_of_notMem hy.sp cs ps b ds hp hm z
    have eq := (ECy.coeff_eq_on_chart (z' := 0) hy.sp b chart a ha).mp (e.trans (map_zero _).symm)
    rw [map_zero, map_zero] at eq
    exact eq

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem
