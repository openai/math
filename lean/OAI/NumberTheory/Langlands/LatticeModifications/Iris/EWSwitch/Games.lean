module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch.Discount
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Swan
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Compact
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch.Payload
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Marker-switching handles a finite game

If satellite tariffs (normalized) are indistinguishable by spectators,
any fixed pair of rectangular experiments has a common small passive
test lab, where switch invariance proves the same expense.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch

open Filter PIT
open scoped Ac Topology
variable {I S T : Type} {M : Machine I} {s : Station I}
variable {L : Lamps M} {h : Holders L} {W : ℝ}
variable {X Y Z : Cord (desk s.U h W)}

theorem cleanYears (v : Instruments s.U h W) (hp : ∀ i, (L i).Good) :
    CleanYears s h :=
  v.live.mono fun i hi => ⟨hp i, hi.toValid, fun _ => hi.sal, hi.alpha⟩

abbrev Rate (s : Station I) {h : Holders L} {W : ℝ}
    (X : Cord (desk s.U h W)) (D : Battery M) (k : ℝ) :=
  ∀ᶠ i in s.U.f, (M.bench i).rank (D i) = (X.unit i * k)⁻¹

private theorem pair_rate {D V : Battery M} {k : ℝ}
    (hv : Rate s X V k) (hd : Rate s Y D 1) :
    Rate s (X * Y) (combine D V) k := by
  filter_upwards [hv,hd] with i u v
  rw [combine, Bench.rank_tensor, u, v]
  change _ = (X.unit i * Y.unit i * k)⁻¹
  simp only [mul_inv_rev, mul_one]
  ring

private theorem rate_loss {D : Battery M} {k : ℝ}
    (hd : Rate s X D k) (hk : 0 < k) (A B : X.Cut) :
    X.loss A B = (W * k) • spend s h D A B := by
  rw [Cord.loss, Desk.price, spend, ← Bud.lot_smul]
  apply Bud.lot_congr
  filter_upwards [hd] with i v
  rw [v]
  change gap (A i) (B i) / ((h i).width / W * X.unit i) = _
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  linear_combination -(W * gap (A i) (B i) * (X.unit i)⁻¹ *
      (h i).width⁻¹) * mul_inv_cancel₀ hk.ne'

private theorem lab [SemiRotorKit.{0,0}]
    (v : Instruments s.U h W) {g} (hx : X.Weighs g)
    (cuts : (S → ℝ) → X.Cut) (F : Finset (S → ℝ)) :
    ∃ k, 0 < k ∧ ∃ V, Rate s X V k ∧ SmallRank s (combine X.wire V) ∧
      ∀ f ∈ F, Represented s h (cuts f) V := by
  obtain ⟨k,hk,hg⟩ : ∃ k, 0 < k ∧ g < k := by
    obtain ⟨k,hk⟩ := exists_gt (max g 0)
    exact ⟨k, (le_max_right ..).trans_lt hk, (le_max_left ..).trans_lt hk⟩
  have yr : ∀ᶠ i in s.U.f, ∃ V : M.N i,
      (M.bench i).rank V = (X.unit i * k)⁻¹ ∧
      (M.bench i).rank (X.wire i ⊗ₒ V) ≤ 1 ∧
      ∀ f ∈ F, ∃ E, (M.bench i).rank E = 1 ∧
        ∃ j : Mor E (X.wire i ⊗ₒ V),
          (h i).c.map j ⊤ = (h i).c.wr (cuts f i) V := by
    filter_upwards [hx.pos, hx.gross.eventually (ge_mem_nhds hg), v.live] with i ip ig live
    have r : (h i).c.rank (X.wire i) * (X.unit i * k)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (mul_pos ip hk), mul_comm]
      exact (div_le_iff₀ ip).mp ig
    obtain ⟨V,vr,c⟩ := (v.ready.on i).toReady.compact_battery
      (inv_pos.mpr (mul_pos ip hk)) r (fun f => cuts f i) F
    have rk : (M.bench i).rank V = (X.unit i * k)⁻¹ := (live.rank _).symm.trans vr
    refine ⟨V,rk,?_,?_⟩
    · rw [Bench.rank_tensor, rk, ← live.rank]
      exact r
    · intro f hf
      obtain ⟨E,re,j⟩ := c f hf
      exact ⟨E,(live.rank _).symm.trans re,j⟩
  obtain ⟨V,hV⟩ := choose_year (fun i => tUnit _) yr
  obtain ⟨rv,bv⟩ := eventually_and.mp hV
  obtain ⟨bv,tests⟩ := eventually_and.mp bv
  refine ⟨k,hk,V,rv,bv,fun f hf => ?_⟩
  obtain ⟨E,hE⟩ := choose_year (fun _ => tUnit _) (tests.mono fun _ t => t f hf)
  obtain ⟨r,e⟩ := eventually_and.mp hE
  exact ⟨E,r.mono fun _ i => i.le, choose_year (fun _ => 0) e⟩

private theorem thick_pay (hW : 0 < W) {p : Tariff S X} (hp : p.Thick)
    {f} (hf : Fair f) : Wide s h (p.pay f) := by
  obtain ⟨t,ht,l⟩ := hp f hf
  refine ⟨t/W, div_nonneg ht hW.le, ?_⟩
  filter_upwards [l] with i hi
  change (h i).g.postpone ((h i).width / W * t) ⊤ ≤ _ at hi
  rw [(h i).g.postpone_top, show (h i).width / W * t = (h i).width * (t/W) by ring] at hi
  exact hi

private theorem wide_delay {A : X.Cut} (u : Wide s h A) (hW : 0 < W)
    {t : ℝ} (ht : 0 ≤ t) : Wide s h (X.delay t A) := by
  have e : X.delay t A = h.push (t/W) A := by
    funext i
    change (tau ((h i).width / W * t) _).push _ = _
    rw [show (h i).width / W * t = (h i).width * (t/W) by ring]
    rfl
  rw [e]
  exact u.push (div_nonneg ht hW.le)

private theorem wide_peel {A : X.Cut} (u : Wide s h A) (hW : 0 < W)
    {t : ℝ} (ht : 0 ≤ t) : Wide s h (X.peel t A) := by
  have e : X.peel t A = h.pull (t/W) A := by
    funext i
    change (tau ((h i).width / W * t) _).pull _ = _
    rw [show (h i).width / W * t = (h i).width * (t/W) by ring]
    rfl
  rw [e]
  exact u.pull (div_nonneg ht hW.le)

open Tariff (Test)

private theorem wide_test (hW : 0 < W) {p : Tariff S X} (hp : p.Thick)
    {q : Tariff T Y} (hq : q.Thick)
    {safe} {l : Test S T} (hl : l.Fits safe) : Wide s h (l.eval p q) := by
  induction l with
  | rectangle f g =>
      exact (thick_pay hW hp hl.1).box (thick_pay hW hq hl.2.1)
  | inf _ _ a b => exact (a hl.1).inf (b hl.2)
  | sup _ _ a _ => exact (a hl.1).sup
  | delay t l a => exact wide_delay (X := X * Y) (a hl.2) hW hl.1
  | peel t l a => exact wide_peel (X := X * Y) (a hl.2) hW hl.1

open scoped Classical in
private def atoms : Test S T → Finset (S → ℝ)
  | .rectangle f _ => {f}
  | .inf l r | .sup l r => atoms l ∪ atoms r
  | .delay _ l | .peel _ l => atoms l

abbrev Ticket (safe : (T → ℝ) → Prop) := {g // Fair g ∧ (g = 0 ∨ safe g)}

variable [Serre.Available.{0}]

private theorem test_ship (hc : CleanYears s h)
    (p : Tariff S X) (q : Tariff T Y) (r : Tariff T Z)
    {safe} {D E : Battery M} (e : Ship s L (X * Y).wire D (X * Z).wire E)
    (l : Test S T) (hl : l.Fits safe)
    (same : ∀ f ∈ atoms l, ∀ g : Ticket safe,
      Same h e (X.rect Y (p.pay f) (q.pay g)) (X.rect Z (p.pay f) (r.pay g))) :
    Same h e (l.eval p q) (l.eval p r) := by
  classical
  induction l with
  | rectangle f g =>
      exact same f (by simp [atoms]) ⟨g,hl.2⟩
  | inf _ _ a b =>
      rw [atoms] at same
      exact (a hl.1 fun f hf => same f (Finset.mem_union_left _ hf)).inf hc
        (b hl.2 fun f hf => same f (Finset.mem_union_right _ hf))
  | sup _ _ a b =>
      rw [atoms] at same
      exact (a hl.1 fun f hf => same f (Finset.mem_union_left _ hf)).sup hc
        (b hl.2 fun f hf => same f (Finset.mem_union_right _ hf))
  | delay t l a =>
      rw [atoms] at same
      exact (a hl.2 same).push hc (fun i => (h i).width / W * t)
  | peel t l a =>
      rw [atoms] at same
      exact (a hl.2 same).pull hc (fun i => (h i).width / W * t)

theorem games [SemiRotorKit.{0,0}]
    (v : Instruments s.U h W) (hL : ∀ i, (L i).Good)
    {p : Tariff S X} {q : Tariff T Y} {r : Tariff T Z}
    (hp : p.Thick) (hq : q.Thick) (hr : r.Thick)
    {g} (hx : X.Weighs g) {D E} (hd : Rate s Y D 1) (he : Rate s Z E 1)
    {safe : (T → ℝ) → Prop}
    (sim : Similar s
      (fun k : Ticket safe => trail (raw h (q.pay k)) D)
      (fun k => trail (raw h (r.pay k)) E)) :
    p.Switches q r safe := by
  classical
  intro l t hl ht
  obtain ⟨c,hc,V,rv,hv,rep⟩ := lab v hx p.pay (atoms l ∪ atoms t)
  have clean := cleanYears (s := s) v hL
  obtain ⟨e,same⟩ := sim.ship_box clean hv
  have sl := test_ship clean p q r e l hl
    (fun f hf => same _ (rep _ (Finset.mem_union_left _ hf)))
  have st := test_ship clean p q r e t ht
    (fun f hf => same _ (rep _ (Finset.mem_union_right _ hf)))
  rw [rate_loss (pair_rate rv hd) hc, rate_loss (pair_rate rv he) hc,
    sl.spend st clean (wide_test v.pos hp hq ht) (wide_test v.pos hp hr ht)]

open Supply

private def aux (M : Machine I) (s : Station I) (m : I → Marker) : Battery M :=
  fun i => ((M.bench i).has_rank (s.unit m i)⁻¹
    (inv_nonneg.mpr (Scale.unit_pos ..).le)).choose

private abbrev stamp (M : Machine I) (s : Station I) (m : I → Marker) : Stamp M :=
  ⟨m, aux M s m⟩

variable {m n : I → Marker} {A : I → Tokens}

omit [Serre.Available.{0}] in
private theorem aux_rank (i) :
    (M.bench i).rank (aux M s m i) = (s.unit m i)⁻¹ :=
  ((M.bench i).has_rank _ (inv_nonneg.mpr (Scale.unit_pos ..).le)).choose_spec

omit [Serre.Available.{0}] in
private theorem stamp_scale (i) : (stamp M s m).scale s i = 1 :=
  (congrArg (s.unit m i * ·) (aux_rank i)).trans
    (mul_inv_cancel₀ (Scale.unit_pos ..).ne')

omit [Serre.Available.{0}] in
private theorem stamp_lies (u : Swan.Ready s m A) : (stamp M s m).Lies s where
  allowed := ⟨u.valid.mono fun _ h => h.2, u.valid.mono fun _ h => h.1.2.2⟩
  mark := (u.valid.mono fun _ h => h.1).and u.gate
  spare := u.spare
  scale_bound := ⟨1,Eventually.of_forall fun i => (stamp_scale i).le⟩

omit [Serre.Available.{0}] in
private theorem stamp_end (u : Swan.Ready s m A) (p : ∀ᶠ i in s.U.f, (A i).Plain) :
    PlainEnd s A (stamp M s m) (mark m A) := by
  filter_upwards [p,u.lag] with i pi lag
  exact ⟨(m i).plain.union pi, deg_union lag.disjoint.symm⟩

omit [Serre.Available.{0}] in
private theorem aux_rate :
    Rate s (Swan.edge s h W m A) (aux M s m) 1 :=
  Eventually.of_forall fun i => by rw [mul_one]; exact aux_rank i

/-- The marker-switching lemma. -/
theorem confirm [SemiRotorKit.{0,0}] : Swan.Kit where
  switches := by
    intro I S T M L h W s A m n X B y p q r safe u
    obtain ⟨g,hx⟩ := u.weighs
    have hL i := (u.anchor.full i).toGood
    apply games u.instruments hL u.thick u.thick_left u.thick_right hx aux_rate aux_rate
    have dc : Draftable s y (pack M A) :=
      draftable s M u.payload.white u.payload.usage.toAllowed
        u.payload.usage.spare.roleSpare
        (Near.from_approach u.payload.approaches u.anchor.pad) u.payload.usage.regular
    have bal : Stamp.Balanced s (stamp M s m) (stamp M s n) :=
      ⟨stamp_lies u.left,stamp_lies u.right,
        Eventually.of_forall fun i => (stamp_scale i).trans (stamp_scale i).symm⟩
    choose P prot here there using (fun g : Ticket safe => u.visible g g.property.1 g.property.2)
    have mid := similar_payload u.anchor bal dc u.left.lag u.right.lag
      (stamp_end u.left u.plain) (stamp_end u.right u.plain) P prot
    refine (Similar.trans (Similar.symm ?_) (mid.trans ?_))
    · exact similar_ble hL (Eventually.of_forall aux_rank) here
    · exact similar_ble hL (Eventually.of_forall aux_rank) there

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch
