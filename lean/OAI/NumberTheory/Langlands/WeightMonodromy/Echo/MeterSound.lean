module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.Results.EchoResults
public import OAI.NumberTheory.Langlands.WeightMonodromy.Listen
public import OAI.NumberTheory.Langlands.EN.Errors
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceCap
import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoSound

/-!
# Calibrating echo readings

This proves both the angular localization API and compatibility of
echo readings in ideal models. The latter includes completion over a
prescribed value; it uses saturation **only for a singleton**.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Echo

open MeasureTheory EN Analysis.Langlands.Square MT Function
open Set (Ioi)

attribute [local instance] calibrated

section Fee

variable {G : Geo finiteKit} {R : Type} [AddCommGroup R]
variable [Caliper G]
variable {P Q : Echo G R}

lemma fee_val {U M : Echo G R}
    (v : U.len + M.len = P.len + Q.len)
    (d : ∀ t, 0 ≤ t → (U.drop t).len + (M.drop t).len =
      (P.drop t).len + (Q.drop t).len) (δ : ℝ) :
    U.fee δ + M.fee δ = P.fee δ + Q.fee δ := by
  have e : U.sq + M.sq = P.sq + Q.sq := by
    simp only [sq_eq, ← mul_add]
    rw [← integral_add (Cuts.int_len U) (Cuts.int_len M),
      ← integral_add (Cuts.int_len P) (Cuts.int_len Q)]
    congr 1
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      d t (le_of_lt ht))
  unfold fee
  rw [add_add_add_comm, ← mul_add, e, v, mul_add, add_add_add_comm]

lemma fee_disjoint (disj : Disjoint P Q) (δ : ℝ) :
    (P ⊔ Q).fee δ = P.fee δ + Q.fee δ := by
  have z : (P ⊓ Q).fee δ = 0 := by rw [fee, disj.eq_bot, len_bot, sq_bot]; ring
  rw [← fee_val (valuation P Q) _ δ, z, add_zero]
  intro t ht
  have d := disj.mono ((facts P).drop_le ht) ((facts Q).drop_le ht)
  rw [sup_drop _ _ ht, disj.eq_bot, bot_drop ht, ← d.eq_bot, valuation]

lemma fee_tap {A : Type} [AddCommGroup A] [Finite A] {p : R →+ A}
    (fit : P.Fits p) {t : ℝ} (ht : 0 ≤ t) (δ : ℝ) :
    let T := tap G p t
    (P ⊔ T).fee δ + (P.trim t).fee δ = P.fee δ + T.fee δ := by
  intro T
  have f : T.Fits p := (rep_tap fit.surj ht).fits
  have b := (show T.Bound t from bound_tap p ht)
  have e : P.trim t = P ⊓ T :=
    le_antisymm (le_inf (trim_le P ht) ((fit.down (trim_le P ht)).le_tap (trim_bound P ht)))
      (le_trim inf_le_left (b.mono inf_le_right))
  have v := valuation P T
  rw [← e] at v
  refine fee_val v (fun s hs => ?_) δ
  rcases le_total t s with l|l
  · rw [sup_drop _ _ hs, (b.up l).drop, ((trim_bound P ht).up l).drop, sup_bot_eq]
  have eq₁ : (P ⊔ T).trim s = T.trim s :=
    le_antisymm (le_trim (((fit.sup f).down (trim_le _ hs)).le_tap ((trim_bound _ hs).up l))
        (trim_bound _ hs))
      (trim_mono hs le_sup_right)
  have eq₂ : (P.trim t).trim s = P.trim s :=
    le_antisymm (trim_mono hs (trim_le _ ht))
      (le_trim (le_trim (trim_le P hs) ((trim_bound P hs).up l)) (trim_bound P hs))
  rw [← Cuts.split (P ⊔ T) hs, ← Cuts.split (P.trim t) hs,
    ← Cuts.split P hs, ← Cuts.split T hs, eq₁, eq₂] at v
  linarith

end Fee

variable {B : Bank} [B.OK]
variable {R S A D : Type}
  [AddCommGroup R] [AddCommGroup S] [AddCommGroup A] [AddCommGroup D]
  [Finite A] [Finite D]
variable {P Q : Echo B.geo R} {p : R →+ A}

section Lamp

variable {s z : Cut} {h k : ℝ}

lemma lamp_bound (hs : MeasurableSet s) (hh : 0 ≤ h) : (lamp B p s h).Bound h := by
  refine ⟨hh, fun _ _ _ hx _ => ?_⟩
  exact (hx ..).emit.trans_id (B.screen_le_c _ hs hh)

lemma lamp_order (hs : MeasurableSet s) (hz : MeasurableSet z) (le : s ≤ᵐ[ω] z)
    (hh : 0 ≤ h) (lk : h ≤ k) :
    lamp B p s h ≤ lamp B p z k := by
  intro _ _ _ hy hx
  refine (hy hx).trans_id (Bank.shade_mono _ (reg_patch hs _) (reg_patch hz _) ?_)
  filter_upwards [le] with x hx
  change x ∈ s → x ∈ z at hx
  by_cases a : x ∈ s
  · simpa [patch,a,hx a] using lk
  · rw [patch, Set.indicator_of_notMem a]
    exact Set.indicator_nonneg (fun _ _ => hh.trans lk) _

lemma lamp_rep (hs : MeasurableSet s) (hh : 0 ≤ h) (hp : Surjective p) :
    (lamp B p s h).Rep p (B.screen _ s h) :=
  ⟨hp, B.c_zero_le_screen _ hs hh, rfl⟩

lemma lamp_refine (hs : MeasurableSet s)
    {q : R →+ D} (hq : Surjective q) (ker : q.ker ≤ p.ker) :
    lamp B p s h ≤ lamp B q s h := by
  obtain ⟨f,rfl⟩ := factor hq ker
  intro X x a hy hx
  have i : Sees (B.shade (labOf D) (patch s h)) x (q ∘ a) := hy hx
  exact i.comp (t := B.shade (labOf A) (patch s h)) f (Bank.shade_additive (labOf D) (labOf A) (reg_patch hs _) f)

lemma lamp_univ : lamp B p Set.univ h = tap B.geo p h := by
  unfold lamp Bank.screen tap
  rw [show patch Set.univ h = fun _ => h by ext; simp [patch], Bank.shade_const]

lemma lamp_sup [ShadeJoinAPI B] (hs : MeasurableSet s) (hh : 0 ≤ h) :
    lamp B p s h ⊔ lamp B p sᶜ h = tap B.geo p h := by
  apply le_antisymm
  · rw [← lamp_univ]
    exact sup_le
      (lamp_order hs .univ (Filter.Eventually.of_forall fun _ _ => trivial) hh le_rfl)
      (lamp_order hs.compl .univ (Filter.Eventually.of_forall fun _ _ => trivial) hh le_rfl)
  intro X x g hy hx
  have a := ShadeJoinAPI.sees_sup (A := labOf A) (B := B) (x := x) (f := p ∘ g)
    (reg_patch hs _) (reg_patch hs.compl _) (hy.1 hx) (hy.2 hx)
  have e : patch s h ⊔ patch sᶜ h = fun _ => h := by
    ext y; by_cases hy : y ∈ s <;> simp [patch, hy, hh]
  rw [e, Bank.shade_const] at a
  exact a

variable [EmErrorTheorem]

lemma lamp_fee (hs : MeasurableSet s) (hh : 0 ≤ h) (hp : Surjective p) (δ : ℝ) :
    (lamp B p s h).fee δ = Real.log (Nat.card A) * ω.real s * (h + δ * h^2) := by
  have d := (lamp_rep (B := B) hs hh hp).details
  rw [fee, ← d.lon_eq, ← d.sq_eq, mul_assoc]
  exact B.cap_screen _ hs h δ

lemma lamp_len (hs : MeasurableSet s) (hh : 0 ≤ h) (hp : Surjective p) :
    (lamp B p s h).len = Real.log (Nat.card A) * ω.real s * h := by
  simpa [fee] using lamp_fee (B := B) hs hh hp 0

variable [ShadeJoinAPI B]

lemma lamp_disjoint (hs : MeasurableSet s) (hh : 0 ≤ h) (hp : Surjective p) :
    Disjoint (lamp B p s h) (lamp B p sᶜ h) := by
  rw [disjoint_iff, ← len_eq_zero]
  have v := valuation (lamp B p s h) (lamp B p sᶜ h)
  rw [lamp_sup hs hh, ← lamp_univ, lamp_len .univ hh hp, lamp_len hs hh hp,
    lamp_len hs.compl hh hp, measureReal_compl hs] at v
  linarith

lemma lamp_back (hs : MeasurableSet s) (hh : 0 ≤ h)
    (l : P ≤ lamp B p s h) : Lit B P s h := by
  refine ⟨hs, hh, ?_⟩
  intro U _ _ q fit
  obtain ⟨_,_,_,r,hr,rp,rq⟩ := refine_two p q
  have b : P.Bound h := (lamp_bound hs hh).mono l
  have t := le_inf (l.trans (lamp_refine hs hr rp)) (fit.le_tap b)
  rw [← lamp_sup hs hh, sup_comm, ← inf_sup_assoc_of_le _ (lamp_refine hs hr rq)] at t
  have d : Disjoint (lamp B r s h) (lamp B q sᶜ h) :=
    (lamp_disjoint hs hh hr).mono_right (lamp_refine hs.compl hr rq)
  rwa [d.eq_bot, bot_sup_eq] at t

lemma dark (l : Lit B P s h) (m : Lit B Q z k) (le : s ≤ᵐ[ω] (zᶜ : Cut)) :
    Disjoint P Q := by
  obtain ⟨d,f,g⟩ := exists_common P Q
  apply (lamp_disjoint m.meas (l.nonneg.trans (le_max_left h k)) f.surj).symm.mono
  · exact (l.le_lamp f).trans
      (lamp_order l.meas m.meas.compl le l.nonneg (le_max_left ..))
  · exact (m.le_lamp g).trans
      (lamp_order m.meas m.meas Filter.EventuallyLE.rfl m.nonneg (le_max_right ..))

lemma lit_facts (l : Lit B P s h) : LitFacts B P s h where
  bound := (lamp_bound l.meas l.nonneg).mono (l.le_lamp (present P).fits)
  pull f := by
    have t := pull_mono f (l.le_lamp (present P).fits)
    rw [lamp, pull_test] at t
    exact lamp_back l.meas l.nonneg t
  up hs le hh := ⟨hs,l.nonneg.trans hh, fun f =>
    (l.le_lamp f).trans (lamp_order l.meas hs le l.nonneg hh)⟩
  disjoint m le := fee_disjoint (dark l m le)
  overlay := by
    intro A _ _ p fit t ht δ
    have a : Lit B (P ⊔ lamp B p s t) s (max h t) :=
      lamp_back (p := p) l.meas (ht.trans (le_max_right ..)) (sup_le
        ((l.le_lamp fit).trans (lamp_order l.meas l.meas Filter.EventuallyLE.rfl
          l.nonneg (le_max_left ..)))
        (lamp_order l.meas l.meas Filter.EventuallyLE.rfl ht (le_max_right ..)))
    have b : Lit B (lamp B p sᶜ t) sᶜ t := lamp_back l.meas.compl ht le_rfl
    have e := fee_tap fit ht δ
    dsimp only at e
    rw [← lamp_sup l.meas ht, ← sup_assoc, fee_disjoint (dark b a Filter.EventuallyLE.rfl).symm,
      fee_disjoint (lamp_disjoint l.meas ht fit.surj)] at e
    linarith

end Lamp

section Hear

variable [FiniteAPI B.geo] [EmErrorTheorem]
variable {m : Model B} {f : Ω → R}

lemma reads_feed {C E : AL} {u : Ω → C} (hu : m.FloorTap u)
    (a : C.Hom E) (e : Em B.geo E) :
    m.Read (Feed.exactVal a e) u ↔ m.Read e (a ∘ u) := by
  have low := hu.read C id
  rw [Bank.shade_const] at low
  have j (s : Scene B.geo) :
      Sees (Feed.exactVal a e) s.x (u ∘ s.draw) ↔
        Sees (Em.c B.geo C 0) s.x (u ∘ s.draw) ∧ Sees e s.x (a ∘ u ∘ s.draw) :=
    Em.emit_pull_iff Feed.ok (.exact _ a) 0 e ⟨_,trivial⟩ s.x
  exact ⟨fun h => h.yields (hu.cyl.map a) fun s h => ((j s).mp h).2,
    fun h => low.yields₂ h hu.cyl fun s hl he => (j s).mpr ⟨hl,he⟩⟩

lemma reads_mono (hf : m.FloorTap f) {q : R →+ D}
    {e : Probe B A} {d : Probe B D} (le : Echo.test p e ≤ Echo.test q d) :
    m.Read d (q ∘ f) → m.Read e (p ∘ f) := by
  obtain ⟨_,_,_,r,hr,rp,rq⟩ := refine_two p q
  obtain ⟨a,rfl⟩ := factor hr rp
  obtain ⟨b,rfl⟩ := factor hr rq
  have h := (le_iff (test_feed hr a e) (test_feed hr b d)).mp le
  exact fun hq => (reads_feed (hf.map r) (labHom a) _).mp
    (((reads_feed (hf.map r) (labHom b) _).mpr hq).mono h)

lemma listens (hf : m.FloorTap f) {e : Probe B A} (he : Echo.test p e = P) :
    m.Ear P f ↔ m.Read e (p ∘ f) := by
  have h := he.trans (present P).eqn.symm
  exact ⟨fun k => reads_mono hf h.le k.has, fun k => ⟨hf, reads_mono hf h.ge k⟩⟩

lemma listens_bot (hf : m.FloorTap f) : m.Ear ⊥ f := by
  apply (listens hf (rep_bot (present (⊥ : Echo B.geo R)).surj).eqn).mpr
  rw [← Bank.shade_const]
  exact hf.read _ _

variable [TapAPI B]

lemma listener (m : Model B) (P : Echo B.geo R) : Heard m P where
  sup := by
    intro Q f
    by_cases hf : m.FloorTap f
    · obtain ⟨d,u,v⟩ := exists_common P Q
      rw [listens hf (u.rep.sup v.rep).eqn, listens hf u.rep.eqn, listens hf v.rep.eqn]
      exact ⟨fun k => ⟨k.mono le_sup_left, k.mono le_sup_right⟩,
        fun ⟨h,k⟩ => h.yields₂ k h.cyl fun _ a b => (Em.emit_sup ..).mpr ⟨a,b⟩⟩
    · exact iff_of_false (fun h => hf h.low) (fun h => hf h.1.low)
  const c := ⟨Model.tap_const .., Model.read_const ..⟩
  add h k := by
    refine ⟨(h.low.pair k.low (.const _)).map (fun v => v.1 + v.2), ?_⟩
    change m.Read P.display.e (fun w => P.display.map (_ + _))
    simp only [map_add]
    exact Model.Read.add h.has k.has
  sub h k := by
    refine ⟨(h.low.pair k.low (.const _)).map (fun v => v.1 - v.2), ?_⟩
    change m.Read P.display.e (fun w => P.display.map (_ - _))
    simp only [map_sub]
    exact Model.Read.sub h.has k.has

lemma meter_sound [ShadeJoinAPI B] : MeterAPI B where
  heard := listener
  lit := lit_facts
  lamp_ok _ _ _ hs hh :=
    ⟨lamp_rep hs hh, lamp_back hs hh, lamp_fee hs hh, fun h => h ▸ lamp_univ⟩
  bot := listens_bot
  test_iff hf := listens hf rfl
  low m := m.tap_zero

end Hear

section Complete

variable [EmErrorTheorem]
variable {F : Echo B.geo (R × S)} {q : S →+ D}

/-- A display over a product of finite groups. -/
lemma joint_ports (F : Echo B.geo (R × S)) (P : Echo B.geo R) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A)
      (D : Type) (_ : AddCommGroup D) (_ : Finite D)
      (p : R →+ A) (q : S →+ D),
      P.Fits p ∧ Surjective q ∧ F.Fits (p.prodMap q) := by
  let l := F.display.map.comp (.inl ..)
  let r := F.display.map.comp (.inr ..)
  obtain ⟨A,_,_,p,hp,h,h'⟩ := refine_two P.display.map l
  let q := r.rangeRestrict
  have hq : Surjective q := r.rangeRestrict_surjective
  refine ⟨_,_,inferInstance,_,_,inferInstance,p,q,(present P).upward hp h,hq,
    (present F).upward (hp.prodMap hq) ?_⟩
  rintro ⟨x,y⟩ e
  change (p x, q y) = (0,0) at e
  have a : l x = 0 := h' (show x ∈ _ from congrArg Prod.fst e)
  have b : r y = 0 := congrArg (fun v => v.2.val) e
  change F.display.map (x,y) = 0
  rw [show (x,y) = (x,0) + (0,y) by simp, map_add]
  exact (congrArg₂ (· + ·) a b).trans (add_zero _)

lemma first_eq {x : Em B.geo ((labOf A).prod (labOf D))} {y : Em B.geo (labOf A)}
    (rp : P.Rep p y) (hq : Surjective q) (rx : F.Rep (p.prodMap q) x)
    (le : P.pull (.fst ..) ≤ F)
    (len : F.len ≤ P.len + (F.pull (.inr ..)).len) :
    (grade (A := (labOf A).lab) (B := (labOf D).lab) x.state).1 = y.state := by
  let G := ALab.Flag.split (labOf A) (labOf D)
  have t : (P.pull (.fst R S)).Rep (p.prodMap q) (Feed.exactVal G.p y) :=
    rp.pull_feed (f := .fst ..) _ rx.surj rfl
  have k : (F.pull (.inr ..)).Rep q (x.ker G) := by
    rw [← Feed.ker G rx.nonneg]
    exact rx.pull_feed (f := .inr ..) _ hq
      (DFunLike.ext _ _ fun z => Prod.ext (map_zero p).symm rfl)
  have h : y ≤ x.quot G :=
    (Em.le_quot _).mpr ((Feed.le_iff _ _ rx.nonneg).mp ((le_iff t rx).mp le))
  have e : y = x.quot G := by
    refine eq_of_le_of_rk_ge h ?_
    suffices rk (x.quot G) + rk (x.ker G) ≤ rk y + rk (x.ker G) from le_of_add_le_add_right this
    rw [Em.rk_quot_add_ker]
    exact (rx.size.1.trans_le len).trans_eq (congrArg₂ (· + ·) rp.size.1.symm k.size.1.symm)
  rw [e, Em.state_quot, ALab.Flag.quot]
  simp [G]

variable [FiniteAPI B.geo] [TapAPI B]

lemma final_value (le : P.pull (.fst ..) ≤ F)
    (len : F.len ≤ P.len + (F.pull (.inr ..)).len)
    {m : Model B} {u} (h : m.Ear P u) :
    ∃ v : Ω → S, m.Ear F (fun w => (u w,v w)) := by
  obtain ⟨A,_,_,D,_,_,p,q,hp,hq,r⟩ := joint_ports F P
  let x : Em B.geo ((labOf A).prod (labOf D)) := F.view (p.prodMap q)
  have e := first_eq hp.rep hq r.rep le len
  have hu := (listens h.low hp.rep.eqn).mp h
  obtain ⟨z,hz,k⟩ := m.sat (labOf A) (labOf D) (p ∘ u) hu.1 {x} (Set.singleton_nonempty _)
    (directedOn_singleton _) (by rintro _ rfl; exact ⟨_,e,hu.2⟩)
  have k' : m.Read x (fun w => (p (u w), z w)) :=
    ⟨hu.1.map₂ hz Prod.mk, k x rfl⟩
  have low := k'.mono r.rep.pos
  rw [← Bank.shade_const] at low
  have t := (low.tap (.const _)).map (fun v => surjInv hq v.2)
  refine ⟨surjInv hq ∘ z, (listens (h.low.pair t (.const _)) r.rep.eqn).mpr ?_⟩
  change m.Read x (fun w => (p (u w), q (surjInv hq (z w))))
  simpa only [rightInverse_surjInv hq _] using k'

end Complete
variable [EmErrorTheorem] [FiniteAPI B.geo] [TapAPI B] [ShadeJoinAPI B]

/-- Console assumptions from the emitter and meter packages. -/
public theorem consoleFrom : Console B where
  caliper := calibrated
  meter := meter_sound
  ok := inferInstance
  finite := inferInstance
  tap := inferInstance
  complete _ _ := final_value

end OAI.NumberTheory.Langlands.WeightMonodromy.Echo
