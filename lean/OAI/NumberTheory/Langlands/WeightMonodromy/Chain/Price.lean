module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Transport
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Chord

/-!
# Price comparison using the deformation's impulse

Completes the abstract comparison argument K3. Interpolate and
transport an almost minimizer, then use the drive comparison inequality.
Reading implications in models are used via the uniform displacement
estimate as rear height grows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set
open Filter EN

variable {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom} {J : Job}

namespace Bench

variable (w : Bench O J) {b : Board}

def tests (f g : Image) (a : Ω → w.A) (r : Em B.geo w.field) : Set (Test B.geo) :=
  {test (w.probe f) w.x,test (w.probe g) w.y,test r a}

lemma supports (hb : w.board ≤ b)
    (f g : Image) {a} (ha : ReadsOnly b.slots a) (r) :
    Supported b.slots (w.tests f g a r) :=
  ⟨((finite_singleton _).insert _).insert _, by
    rintro _ (rfl|rfl|rfl)
    · exact w.reads_x hb
    · exact w.reads_y hb
    · exact ha⟩

variable [PriceAPI B] {f g : Image} {r s : Em B.geo w.field}
  {a c : Ω → w.A}

lemma export_test (U : Tape b.slots) (hb : w.board ≤ b)
    (ha : ReadsOnly b.slots a) (hc : ReadsOnly b.slots c)
    (h : ∀ M, w.ask M f g → M.Read r a → M.Read s c)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∀ᶠ R in atTop, ∀ z : U.Space B,
      Ready B b R z U.draw → w.SplitAsk f g z U.draw →
      miss r z (a ∘ U.draw) ≤ η → miss s z (c ∘ U.draw) ≤ ε := by
  have hs : Supported b.slots {test s c} :=
    ⟨finite_singleton _,by rintro _ rfl; exact hc⟩
  have imp : ∀ M, allTests B (w.tests f g a r) M → allTests B {test s c} M := by
    simp only [allTests,tests,forall_mem_insert,mem_singleton_iff,forall_eq]
    exact fun M h0 => h M ⟨h0.1,h0.2.1⟩ h0.2.2
  obtain ⟨η,hη,k⟩ := PriceAPI.near (w.supports hb f g ha r) hs imp he
  refine ⟨η,hη,?_⟩
  filter_upwards [k] with R hk z hr hf hx
  refine hk U.A z _ hr ?_ (test s c) rfl
  rintro _ (rfl|rfl|rfl)
  · exact hf.1.zero.trans_le hη.le
  · exact hf.2.zero.trans_le hη.le
  · exact hx

lemma export_ask (U : Tape b.slots) (hb : w.board ≤ b)
    (hc : ReadsOnly b.slots c)
    (h : ∀ M, w.ask M f g → M.Read s c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z : U.Space B, Ready B b R z U.draw → w.SplitAsk f g z U.draw →
      miss s z (c ∘ U.draw) ≤ ε := by
  obtain ⟨_,hn,k⟩ := w.export_test (r := w.probe f) U hb (w.reads_x hb) hc
    (fun M h0 _ => h M h0) he
  exact k.mono (fun _ hk z hr hf => hk z hr hf (hf.1.zero.trans_le hn.le))

lemma approximate (U : Tape b.slots) (hb : w.board ≤ b)
    (hz : ReadsOnly b.slots w.z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∃ z : U.Space B,
      Ready B b R z U.draw ∧ w.SplitAsk J.initial 0 z U.draw ∧
      Sees (w.probe J.demand) z (w.z ∘ U.draw) ∧
      cost J.δ z - base B b R J.δ ≤ price J.δ w.start + ε := by
  have hu : UsesCtx w.keys w.start :=
    .and (.and (.read w.uses_x) (.read w.uses_y)) (.read w.uses_z)
  have h := PriceAPI.approx J.δpos.le U (w.supports hb J.initial 0 hz (w.probe J.demand)) hu
    (by
      simp only [allTests,tests,forall_mem_insert,mem_singleton_iff,forall_eq]
      exact fun _ h => ⟨h.1.1,h.1.2,h.2⟩) he
  simp only [Actual,tests,forall_mem_insert,mem_singleton_iff,forall_eq] at h
  exact h.mono (fun _ ⟨z,hr,⟨h₁,h₂,h₃⟩,h₄⟩ => ⟨z,hr,⟨h₁,h₂⟩,h₃,h₄⟩)

variable [O.OK] [B.OK] [EmCore B.geo] [TapAPI B]

lemma fresh_port (hf : Scoped J J.anchor f) (hg : Scoped J J.drive g)
    (h : ∀ M, w.ask M f g → M.Read s w.result) :
    ∀ᶠ R in atTop, miss s (w.both R f g).state w.port ≤ J.tol := by
  filter_upwards [eventually_ge_atTop 0,
    w.export_ask w.tape le_rfl (w.reads_result le_rfl) h J.tol_pos] with R hR k
  have hr := w.both_ready hR hf hg
  rw [← w.draw_result]
  exact k _ hr ((w.both_ready_iff le_rfl hf hg hr).mp (by rw [w.draw_input]; exact Sees.self _))

end Bench

variable [O.OK] [B.OK] [EmCore B.geo] [FiniteAPI B.geo] [TapAPI B] [PriceAPI B] [TransportAPI B]
  {D : Bend J}

theorem gap_of_impulse (w : Bench O J)
    (h : D.Valid) (rules : D.Rules w) (imp : D.Impulse w) : w.Gap := by
  -- Board large enough to support the chain.
  obtain ⟨b,hz,hb⟩ :=
    (w.uses_z.eventually_board.and (eventually_ge_atTop w.board)).exists
  let U := b.tape
  -- Export the endpoint and recovery rules; work at one large rear height.
  obtain ⟨η,hη,k⟩ := w.export_test U hb hz (w.reads_result hb) rules.recover J.tol_pos
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  obtain ⟨R,hbase,hboost,hrec,hend,x,hx,ha,hd,hcost⟩ :=
    ((w.fresh_port h.uA h.uB rules.base).and
      ((w.fresh_port h.uA h.vB rules.boost).and (k.and
        ((w.export_ask U hb hz rules.endpoint hη).and (w.approximate U hb hz he))))).exists
  have hR := hx.nonneg
  have seen_x := (w.both_ready_iff hb J.initial_scoped scoped_zero hx).mpr ha
  -- Transport onto the input-only tape.
  obtain ⟨z,y,rz,seen_z,hg,bill_y⟩ :=
    transport_segment w.tape U hb J.δ J.δpos.le (w.reads_input le_rfl) w.draw_input
      (w.both_ready hR J.initial_scoped scoped_zero)
      (w.both_ready hR h.zA h.zB)
      (w.both_pos hR J.initial_scoped scoped_zero)
      (w.both_pos hR h.zA h.zB) hx seen_x h.time
  -- The interpolated candidate gets the upgraded monomial reading;
  -- this and the input reading pass to y.
  have hz' := hend _ rz ((w.both_ready_iff hb h.zA h.zB rz).mp seen_z)
  have middle := miss_interp (hd.zero.trans_le hη.le) hz' (h.chord_out w) h.time
  have seen := sees_interp seen_x seen_z (h.chord_both w hR)
  have hr := ready_interp hx rz D.τ
  have pad := hrec _ hr ((w.both_ready_iff hb h.uA h.uB hr).mp seen) middle
  have pad_y : miss (w.probe D.plus) y w.port ≤ J.tol := by
    rw [← w.draw_result]
    exact (hg _ (w.reads_result le_rfl)).trans pad
  have seen_y : Sees (w.both R D.uA D.uB) y id := by
    rw [← w.draw_input]
    exact hg.sees (w.reads_input le_rfl) seen
  have val := J.upper_cross hbase hboost pad_y seen_y (h.boost_order w hR)
    (h.pad_dist w) (h.boost_dist w hR) (imp R hR)
  rw [← h.chord_both w hR, w.cap_initial hR] at bill_y
  exact ((le_sub_iff_add_le.mp (le_trans val bill_y)).trans hcost)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
