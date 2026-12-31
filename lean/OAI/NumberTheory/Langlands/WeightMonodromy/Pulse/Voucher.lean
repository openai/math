module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Segment
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Flow
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Hear

/-!
# Exporting a polarized segment

A voucher plays two roles:

* It supplies target *seed states* on a common tape with a
  bound on cost. They read the output.
* Once we have target states compatible with these seeds (e.g.
  seeds tensored and then upgraded), we can maintain the relay
  transfer at some fee so as to ensure:
  - the output is again read;
  - a certain minimum expenditure on the tape is guaranteed
    whenever the output is also read at a scalar tap.

Here compatible just means displacements out of the tape (and
lowness) are preserved.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT NumberField Filter

variable {ι : Type} {N : Network ι} {K : GField}

/-- Bath: reading at scalar tap on a prefix of the digits. -/
abbrev Bath {G : Geo finiteKit} {X : L} (p : Nat.Primes) (a : ℕ)
    (H : ℝ) (x : State G X) (z : X → 𝓞 K) : Prop :=
  Sees (Em.c G (labOf (Word K p a)) H) x (red K p a ∘ z)

structure Voucher (N : Network ι) (P : Target N.web K) (H : ℝ) (a : ℕ)
    (w loss : ℝ) where
  T : AL
  z : T → 𝓞 K
  fits : Fits z w
  allowance : ℝ
  rate : ℝ
  seed : N.Candidates T.lab
  low (i) : LowAll (seed i) 0
  read (i) : (P (some i)).Reads (seed i) z
  price (i) : cost N.δ (seed i) ≤ allowance
  redeem (X : AL) (p : X → T) (x : N.Candidates X.lab) :
    (∀ i, Flow (seed i) id (x i) p) →
    ∃ y : N.GoalState X.lab,
      LowAll y 0 ∧ Maintains y (N.send x) ∧ (P none).Reads y (z ∘ p) ∧
      cost N.δ y ≤ cost N.δ (N.send x) + rate ∧
      ∀ q : N.GoalState T.lab, Flow y p q id → Bath N.p a H q z →
        allowance + rate + bill N.web K H a - loss ≤ cost N.δ q

namespace Network

scoped instance fine_bank [h : FineWeb N.web] (i) : Fine (N.b i) := h.fine i

lemma nonneg (N : Network ι) [FineWeb N.web] : 0 ≤ N.δ := N.web.nonneg

namespace Law

variable [FineWeb N.web] (l : N.Law)
include l

lemma constant {X : L} {x : N.Candidates X} {A : AL} {f t}
    (h : ∀ i, Sees (Em.c _ A t) (x i) f) :
    Sees (Em.c _ A t) (N.send x) f := by
  rw [← N.dst.shade_const]
  apply l.sees_shade (reg_const _)
  intro i
  rw [(N.src i).shade_const]
  exact h i

lemma low {X : L} {x : N.Candidates X}
    (h : ∀ i, LowAll (x i) 0) : LowAll (N.send x) 0 :=
  fun A f => l.constant (A := A) (f := f) fun i => h i A f

lemma ready {X : L} {x : N.Candidates X} {b : Board} {t : ℝ} (ht : 0 ≤ t)
    {d : X → Ω} (h : ∀ i, Ready (N.src i) b t (x i) d) :
    Ready N.dst b t (N.send x) d := by
  refine ⟨ht,l.low (fun i => (h i).low),?_⟩
  rintro r ⟨⟨A,c⟩,hc,hr⟩
  have use (i : ι) : ∀ r ∈ c.rear (N.src i) t, Sees r.r (x i) (r.f ∘ d) :=
    fun r hr => (h i).actual r ⟨⟨A,c⟩,hc,hr⟩
  cases c with
  | leaf i s A =>
    simp only [Paid.rear,List.mem_singleton] at hr
    subst r
    exact l.sees_shade (reg_patch (measurable_trim s).compl _) (fun i => use i _ (List.Mem.head _))
  | frag s A ps port ne =>
    simp [Paid.rear] at hr
    rcases hr with rfl|rfl
    · exact l.sees_shade (reg_patch (measurable_trim s).compl _) (fun i => use i _ (.head _))
    · exact l.sees_shade (reg_patch (measurable_trim s) _) (fun i => use i _ (.tail _ (.head _)))

end Law
end Network

private lemma same_base (B C : Bank) [B.OK] [C.OK] (b : Board) (t δ) :
    base B b t δ = base C b t δ := by
  refine Finset.sum_congr rfl ?_
  rintro ⟨A,c⟩ _
  cases c <;> simp [Paid.rear,test,Bank.cap_screen,measurable_trim]


section Export

variable {B : Bank} [Fine B] {b : Board} {Q : Set (Test B.geo)}
  {z : Ω → 𝓞 K} {P : Echo B.geo (𝓞 K)} {δ ε : ℝ}

omit [Fine B] in
private lemma support_plus (hq : Supported b.slots Q) (t : Test B.geo) (ht : ReadsOnly b.slots t.f) :
    Supported b.slots (insert t Q) :=
  ⟨hq.finite.insert _,by rintro _ (rfl|i); exact ht; exact hq.reads _ i⟩

private lemma seed_large
    (hq : Supported b.slots Q) (hQ : UsesCtx Set.univ (allTests B Q))
    (hz : ReadsOnly b.slots z) (imp : ∀ m, allTests B Q m → m.Ear P z)
    (hδ : 0 ≤ δ) (he : 0 < ε) (T : Tape b.slots) :
    ∀ᶠ t in atTop, ∃ x : State B.geo T.A.lab, Ready B b t x T.draw ∧
      Actual x T.draw Q ∧ P.Reads x (z ∘ T.draw) ∧
      cost δ x - base B b t δ ≤ price δ (allTests B Q) + ε := by
  let v := test P.display.e (P.display.map ∘ z)
  have hs := support_plus hq v (hz.map _)
  have need : allTests B Q ≤ allTests B (insert v Q) := by
    rintro m mq r (rfl|h)
    · exact (imp _ mq).read P.display_rep
    · exact mq r h
  filter_upwards [PriceAPI.approx hδ T hs hQ need he] with t ht
  obtain ⟨x,rx,ax,c⟩ := ht
  exact ⟨x,rx,(fun r hr => ax r (.inr hr)),
    (P.display_rep.reads_iff rx.low).mpr (ax v (.inl rfl)),c⟩

private lemma repair_large [Gear]
    (hq : Supported b.slots Q) (hz : ReadsOnly b.slots z)
    (imp : ∀ m, allTests B Q m → m.Ear P z)
    (hδ : 0 ≤ δ) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ (X : AL) (x : State B.geo X.lab) (d : X → Ω),
      Ready B b t x d → Actual x d Q →
      ∃ y, Maintains y x ∧ P.Reads y (z ∘ d) ∧ cost δ y ≤ cost δ x + ε := by
  let v := test P.display.e (P.display.map ∘ z)
  have sup : Supported b.slots ({v} : Set (Test B.geo)) :=
    ⟨Set.finite_singleton _,by rintro _ (rfl : _ = _); exact hz.map _⟩
  have need : allTests B Q ≤ allTests B {v} := by
    rintro m mq r (rfl : r = _)
    exact (imp _ mq).read P.display_rep
  have hf := fee_nonneg hδ v.r
  have pos : 0 < MT.fee δ v.r + 1 := by positivity
  obtain ⟨η,hη,ev⟩ := PriceAPI.near hq sup need (div_pos he pos)
  filter_upwards [ev] with _ e X x d ready act
  have ok := maintains_promote v.r x (v.f ∘ d)
  refine ⟨_,ok,(P.display_rep.reads_iff (ok.low ready.low)).mpr
    (promote_sees v.r ready.low _), (promote_fee _ _ _ hδ).trans ?_⟩
  gcongr
  have bd := e X x d ready (act.near hη.le) v rfl
  have := miss_nonneg v.r x (v.f ∘ d)
  rw [le_div_iff₀ pos] at bd
  linarith only [bd,this]

private lemma lower
    (hδ : 0 ≤ δ)
    (hq : Supported b.slots Q) (hz : ReadsOnly b.slots z)
    {T : Tape b.slots} {x : State B.geo T.A.lab} {p a H t}
    (ready : Ready B b t x T.draw) (act : Actual x T.draw Q)
    (bath : Bath p a H x (z ∘ T.draw)) :
    price δ (allTests B Q ⊓ fun m => Warm m H (digits p a z)) ≤
      cost δ x - base B b t δ := by
  let v := test (Em.c B.geo (labOf (Word K p a)) H) (digits p a z)
  have s := support_plus hq v (hz.map (red K p a))
  refine PriceAPI.bound hδ T s ?_ ready ?_
  · intro m hm
    refine ⟨fun r hr => hm r (.inr hr),?_⟩
    have h : m.Read (Em.c B.geo (labOf (Word K p a)) H) (digits p a z) := hm v (.inl rfl)
    rw [← B.shade_const] at h
    exact h.tap (IsTap.const H)
  · rintro r (rfl|hr)
    · exact bath
    · exact act r hr

end Export


open scoped Network

variable [Gear] [Finite ι] [FineWeb N.web] (l : N.Law)
  {P : Target N.web K} {H w loss ε : ℝ} {a : ℕ}
include l

private lemma issue_of_offer (he : 0 < ε)
    {C : ∀ i, Ctx (N.b i)} {f d : ℝ} (offer : N.Offer C f)
    {z : Ω → 𝓞 K} (hz : Uses Set.univ z) (hw : Fits z w)
    (hit : ∀ i m, C i m → m.Ear (P i) z)
    (lim : ∀ i, price N.δ (C i) ≤ d)
    (bd : d + f + bill N.web K H a - loss ≤
      price N.δ (C none ⊓ fun m => Warm m H (digits N.p a z))) :
    Nonempty (Voucher N P H a w (loss + 2*ε)) := by
  obtain ⟨Q,s,e,recover⟩ := offer
  obtain rfl : C = _ := funext e
  obtain ⟨b,⟨T⟩,hq,zs⟩ := Gear.board s hz
  have rep := repair_large (hq none) zs (hit none) N.nonneg he
  have ex := eventually_all.mpr (fun i : ι =>
    seed_large (hq (some i)) ⟨_,s _,rfl⟩ zs (hit (some i)) N.nonneg he T)
  obtain ⟨t,ht,fix,seed⟩ := ((eventually_ge_atTop (0:ℝ)).and (rep.and ex)).exists
  choose seed rdy act reads prices using seed
  refine ⟨{ T := T.A
            z := z ∘ T.draw
            fits := fun x => hw _
            allowance := d + ε + base N.dst b t N.δ
            rate := f + ε
            seed := seed
            low := fun i => (rdy i).low
            read := reads
            price := ?_
            redeem := ?_ }⟩
  · intro i
    rw [← sub_le_iff_le_add,same_base N.dst (N.b (some i))]
    exact (prices i).trans (add_le_add (lim _) le_rfl)
  · intro X p x hp
    have start (i) := ((hp i).map T.draw).ready (rdy i)
    have r := l.ready ht start
    obtain ⟨u,m,actU,c⟩ := recover _ _ x (N.send x)
      (fun i => (start i).low) (fun i => ((hp i).map T.draw).actual (act i)) r.low (.refl _)
    have ru := (m.maint.flow _).ready r
    obtain ⟨y,k,read,c'⟩ := fix X u _ ru actU
    refine ⟨y,k.low ru.low,k.trans m.maint,read,?_,?_⟩
    · rw [← add_assoc]; exact c'.trans (add_le_add c le_rfl)
    intro q path bath
    have run := ((k.flow _).trans path).map T.draw
    have e := bd.trans (lower (T := T) N.nonneg (hq none) zs
      (run.ready ru) (run.actual actU) bath)
    linarith only [e]

set_option backward.isDefEq.respectTransparency.types false in
theorem issue (seg : Segment P H 0 a w loss) (he : 0 < ε) :
    Nonempty (Voucher N P H a w (loss + 2*ε)) := by
  obtain ⟨x,pol,fit,hit⟩ := seg Set.univ Set.infinite_univ
  obtain ⟨f,g,offer,coupon,bd⟩ := pol.good.good.paid
  refine issue_of_offer l he (d := x.deal.budget - (f+g)) offer pol.good.uses fit hit ?_ ?_
  · intro i
    have z : price N.web.δ (⊤ : Ctx (N.web.B i)) = 0 := PriceAPI.top N.web.nonneg
    have b := bd i ⊤ .top
    rw [Δ,z,sub_zero,top_inf_eq] at b
    exact le_sub_iff_add_le'.mpr b
  · let E : Ctx (N.web.B N.web.z) := x.deal.ask N.web.z ⊓ fun m => Warm m H (x.dig a)
    have ue : UsesCtx Set.univ E :=
      (pol.good.good.ask _).inf (Warm.usesCtx (pol.good.uses_dig a))
    have h := coupon E ue inf_le_left
    have eq : E ⊓ x.deal.pool = x.req H a := by
      apply le_antisymm
      · exact fun _ i => ⟨i.2,i.1.2⟩
      · exact fun _ i => ⟨⟨pol.good.good.claim _ i.1,i.2⟩,i.1⟩
    rw [Δ,eq] at h
    have p := pol.bound
    rw [bill_zero,Burst.gain] at p
    change _ ≤ price N.web.δ E
    linarith only [p,h]

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
