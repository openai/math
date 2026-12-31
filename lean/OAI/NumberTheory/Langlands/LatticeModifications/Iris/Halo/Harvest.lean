module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Doors

/-!
# Harvest in a strip

Burn the allowed pilot with a piece of the adversarial cut.
The result is in the plant: clipped pane after lag, up to a flag error.
Sensors through permits witness the independent costs in this plant.
Sum these against cell costs.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

set_option linter.unusedSectionVars false

namespace Strip

variable {Z M : Type} [GeneralizedBooleanAlgebra M] {g : Country Z M} {l : LiftSeed Z M d}
variable [Rich l.V] [Rich l.Y] [Rich l.Ym]
variable {e : Play g l} (r : Strip e)
variable (P : M → (l.V*l.Y).Cut) (N : ℝ)
variable (F : Cord d) [Rich F] (G : (e.X*F).Cut)

def plant (π : Finpartition r.Ω) (z : ℝ) :=
  r.lane F ⊓ π.parts.inf fun c => r.set P F G N z c ⊔ r.flag F c

def dig (z : ℝ) :=
  e.X.frame F (e.p.pay r.R.h) ⊓ (e.X*F).peel z G

def seedling := wall F (buy e.p r.R.h)

theorem dug (z : ℝ) :
    post _ (r.dig F G z) = r.seedling F ⊓ lift z (post _ G) := rfl

theorem flags (π : Finpartition r.Ω) :
    r.lane F ⊓ π.parts.inf (r.flag F) = r.flag F r.Ω := by
  unfold flag lane
  rw [←collect e.ready.pair.toGood r.fee e.sun r.up.le r.shine.t_pos.le π, curtain_inf,
    curtain_many]

theorem lane_eq : r.lane F = wall l.Y (e.stage F r.R.fee) := by
  have k : first r.R.fee = Tariff.toll r.R.fee 0 := funext fun _ => (add_zero _).symm
  rw [lane,k,bought_toll e.ready.pair.rectangle r.fee fair_zero,
    bought e.valid.y.toGood,curtain_box]
  rfl

theorem plant_budget (π : Finpartition r.Ω) (z : ℝ) :
    ∑ i, coin r.R.b (wing (r.door F) (r.plant P N F G π z) i) (r.door F i) ≤
      ∑ c ∈ π.parts, coin r.R.b (r.set P F G N z c) (r.flag F c) := by
  apply (wing_budget ..).trans
  refine le_trans ?_ ((coin_many (b := r.R.b) π.parts (r.plant P N F G π z) (r.flag F)).trans (Finset.sum_le_sum
    (fun c hc => ?_)))
  · conv_rhs => rw [←coin_mask]
    exact coin_upper _ (Finset.le_inf fun i _ => (inf_le_inf inf_le_left le_rfl).trans
      ((r.flags F π).trans_le (r.inside F i))) _
  · conv_rhs => rw [←coin_cover]
    exact coin_lower _ (inf_le_of_right_le (Finset.inf_le hc)) _

theorem err_lands (z : ℝ) (c) :
    (e.J F).burn l.Y (r.dig F G z) r.err ≤ r.flag F c := by
  rw [err,Joint.delay_right]
  apply le_trans (lag_le (e.m.commute _ F inf_le_left))
  rw [←curtain_lag]
  apply curtain_le
  apply (lag_le (e.fare r.h r.q fair_zero)).trans
  have id : Tariff.toll (r.R.h+r.R.q) 0 = first r.R.fee := funext fun _ => add_zero _
  rw [id]
  exact reserve e.ready.pair.toGood r.fee c r.up.le r.shine.t_pos.le

theorem allow_lands (n : r.Enough N) {S} (fine : r.Fine N S)
    {z} (hz : 0 ≤ z) (c) :
    (e.J F).burn l.Y (r.dig F G z) (r.allow P S c) ≤
      r.set P F G N z c ⊔ r.flag F c := by
  rw [allow,Joint.burn_sup]
  apply sup_le_sup _ (r.err_lands F G z c)
  obtain ⟨_,pil,det⟩ := fine c
  let f := g.flag r.R.fee c r.lo N
  have through : (e.J F).burn l.Y (r.dig F G z)
      (S c ⊓ (l.V*l.Y).peel r.A (P c)) ≤ curtain F (buy e.r f) := by
    apply ((e.J F).mono l.Y le_rfl inf_le_left).trans
    exact (e.m.commute l.Y F inf_le_left).trans (curtain_le _ (e.transmit pil r.h det))
  have nn := e.valid.T_pos.le.trans n.T
  have m := fair_mark g c r.low.le nn
  have h := fair_flag g r.fee c r.low.le nn
  refine le_inf (through.trans (curtain_le _ (dear e.ready.pair.toGood
    (fair_first r.fee) h (fun j => le_add_of_nonneg_right (m.nonneg j)))))
    ((lag_gc ..).mp (le_inf ?_ ((swallow ..).trans (through.trans (curtain_le _
      (dear e.ready.pair.toGood m h (fun j =>
        le_add_of_nonneg_left (r.fee.nonneg _))))))))
  rw [lag_add r.Ap.le hz, ←Joint.delay_right, ←Joint.delay_left]
  apply (e.J F).mono
  · exact fun i => Mor.push_le_iff.mpr inf_le_right
  · exact fun i => Mor.push_le_iff.mpr inf_le_right

theorem witness (hf : Tariff.Battery F) (n : r.Enough N)
    {S} (fine : r.Fine N S) {π i ε q Q} (permit : r.Permit P S π i ε q Q)
    {z} (hz : 0 ≤ z) :
    r.s • toll (post _ (r.dig F G z)) (wall F (r.source i)) ≤
      coin r.R.b (wing (r.door F) (r.plant P N F G π z) i) (r.door F i)
        + r.s • d.bill ε := by
  have paid : (e.J F).burn q.D (r.dig F G z) Q ≤ wall q.D (e.stage F (r.base i)) :=
    e.sunk r.h (r.bid i) inf_le_left permit.cost
  apply (smul_le_smul_of_nonneg_left (permit.wins hf _) r.sp.le).trans
  rw [smul_add]
  refine add_le_add (r.detector permit.spots paid ?_) le_rfl
  rw [plant, wall_inf,wall_many]
  refine le_inf ?_ (Finset.le_inf fun c hc =>
    ((e.J F).shot _ q (permit.trim c hc)).trans
      (wall_le _ (r.allow_lands P N F G n fine hz c)))
  apply ((q.lens _).push_le paid).trans
  rw [r.lane_eq]
  exact (q.send _).trans (wall_le _ (wall_le _ (wall_le _
    (dear e.ready.thick r.fee (r.base_fair i)
      (fun j => add_le_add le_rfl (r.shine.high i j))))))

theorem basket (hf : Tariff.Battery F) (n : r.Enough N)
    {S} (fine : r.Fine N S) {π ε} (permit : ∀ i, ∃ q Q, r.Permit P S π i ε q Q)
    (budget : ∑ _i : r.R.I, ε ≤ r.R.b*r.H)
    {z} (hz : 0 ≤ z) :
    r.s • toll (r.seedling F ⊓ lift z (post _ G)) (wall F (buy e.p r.R.all)) ≤
      ∑ c ∈ π.parts, coin r.R.b (r.set P F G N z c) (r.flag F c)
        + r.s • d.bill (r.R.b*r.H) := by
  rw [merge_all r.shine e.ready.root.toGood,wall_inf,wall_many]
  rw [←seedling,split_inf,zero_toll.mpr (show _ ≤ r.seedling F from inf_le_left)]
  rw [inf_eq_left.mpr (show _ ≤ r.seedling F from inf_le_left),zero_add,←r.dug]
  choose q Q h using permit
  have test := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    r.witness P N F G hf n fine (h i) hz)
  rw [←Finset.smul_sum,Finset.sum_add_distrib,←Finset.smul_sum,←map_sum] at test
  exact (smul_le_smul_of_nonneg_left (toll_many ..) r.sp.le).trans
    (test.trans (add_le_add (r.plant_budget ..)
      (smul_le_smul_of_nonneg_left (Bud.mono_bill budget) r.sp.le)))

theorem season (hf : Tariff.Battery F) (n : r.Enough N)
    {S} (fine : r.Fine N S) {π ε} (permit : ∀ i, ∃ q Q, r.Permit P S π i ε q Q)
    (budget : ∑ _i : r.R.I, ε ≤ r.R.b*r.H) :
    r.s • (d.bill (r.D * e.net r.H) - (e.X*F).loss ⊤ G) ≤ r.score P F G N π 0 := by
  let f (z) := r.s • toll (lag z (r.seedling F)) (post _ G)
  have f0 : f 0 ≤ r.s • (e.X*F).loss ⊤ G :=
    smul_le_smul_of_nonneg_left (lower_toll le_top _) r.sp.le
  rw [smul_sub, sub_le_iff_le_add', Bud.smul_bill, mul_left_comm]
  apply le_trans _ (add_le_add f0 le_rfl)
  apply two_faces r.dp r.shine.b_pos f (r.score P F G N π)
    (fun _ => smul_nonneg r.sp.le (positive ..))
    (fun _ => Finset.sum_nonneg fun _ _ => positive ..)
  intro z w hz hw hwD
  let price := r.R.b * (1-r.H-r.H) * g.gross e.x
  rw [show r.R.b * (r.s * e.net r.H) = r.s * (price - r.R.b*r.H) by
    unfold Play.net price; ring]
  rw [←Bud.smul_bill,map_sub,smul_sub,sub_le_iff_le_add]
  apply (smul_le_smul_of_nonneg_left
    (profit r.shine e.ready.root (battery hf) (post _ G) hz) r.sp.le).trans
  rw [smul_add,smul_sub,add_assoc]
  apply add_le_add le_rfl
  exact (r.basket P N F G hf n fine permit budget hz).trans
    (add_le_add (r.score_step P F G N n π hz hw hwD) le_rfl)

end Strip

theorem crumb {J : Type*} (s : Finset J) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (∑ _i ∈ s, δ) ≤ ε := by
  let d := ε / (s.card+1)
  refine ⟨d,by unfold d; positivity,?_⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold d
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

variable {Z M : Type} [GeneralizedBooleanAlgebra M] {g : Country Z M} {l : LiftSeed Z M d}
variable [Rich l.V] [Rich l.Y] [Rich l.Ym]

namespace Play

variable (e : Play g l) (P : M → (l.V*l.Y).Cut)
    (Ω : M) (D H : ℝ)

/-- Slot return of effective mass `s`. -/
def Yield (a b s : ℝ) : Prop :=
  ∀ᶠ N in e.depths, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ π : Finpartition Ω in atBot,
      ∀ F : Cord d, ∀ [Rich F], Tariff.Battery F → ∀ G,
        s • (d.bill (D * e.net H) - (e.X*F).loss ⊤ G) ≤
          ∑ c ∈ π.parts, (e.tall P F G N a c - e.tall P F G N b c) + d.bill ε

end Play

theorem Strip.yield [SemiRotorKit.{0,0}]
    {e : Play g l} (r : Strip e) {P} (hP : Cirquee g l P) :
    e.Yield P r.Ω r.D r.H r.lo r.hi r.s := by
  filter_upwards [r.enough,r.fine] with N n ⟨S,fine⟩ ε he
  obtain ⟨δ,hd,k⟩ := crumb (Finset.univ (α := r.R.I)) (mul_pos r.shine.b_pos r.hp)
  filter_upwards [eventually_all.mpr (fun i => r.permit hP n fine i hd),
    e.seep N r.Ω n.T (r.up.trans r.high) r.high_le ε he] with π permits leak F _ hf G
  apply (r.season P N F G hf n fine permits k).trans
  apply le_trans _ (add_le_add le_rfl leak)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  rw [lag_zero]
  exact (e.slope P F G N r.low.le r.lo_hi.le (e.valid.T_pos.le.trans n.T) c).trans
    (add_le_add le_rfl (curtain_toll F (battery hf) _ _).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
