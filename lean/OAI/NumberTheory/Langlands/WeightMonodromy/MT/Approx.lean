module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Pair
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Export
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Repair

/-!
# Price approximation and elementary price rules

Uses both transports (lift and retraction), and export for logic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {A : AL} {X Y : L} {b c : Board}

open _root_.Filter

section

variable {s : Set Slot} {Q R : Set (Test G)}

lemma Supported.empty : Supported s (∅ : Set (Test G)) :=
  ⟨finite_empty,by simp⟩

lemma Supported.union (h : Supported s Q) (k : Supported s R) :
    Supported s (Q ∪ R) :=
  ⟨h.finite.union k.finite,fun t ht => ht.elim (h.reads t) (k.reads t)⟩

lemma Supported.singleton (t : Test G) (hf : ReadsOnly s t.f) :
    Supported s {t} :=
  ⟨finite_singleton _, by rintro _ rfl; exact hf⟩

lemma Actual.union {x : State G X} {n : X → Ω} (h : Actual x n Q) (k : Actual x n R) :
    Actual x n (Q ∪ R) :=
  fun t ht => ht.elim (h t) (k t)

lemma allTests_union {Q R} {m : Model B} :
    allTests B (Q ∪ R) m ↔ allTests B Q m ∧ allTests B R m := by
  simp [allTests,or_imp,forall_and]

lemma allTests_singleton {r : Em B.geo A} {f} {m : Model B} :
    allTests B {test r f} m ↔ m.Read r f := by
  simp only [allTests,mem_singleton_iff,forall_eq]; rfl

end

namespace Cost

variable {δ : ℝ} {S : Set ℕ} {C D : Ctx B} {Q : Set (Test B.geo)}

variable [FiniteAPI B.geo]

private lemma promote_all {x : State B.geo X} {draw : X → Ω} {H}
    (hx : Ready B b H x draw) (hq : Q.Finite) :
    ∃ y : State B.geo X, Ready B b H y draw ∧ Actual y draw Q := by
  induction Q, hq using Set.Finite.induction_on with
  | empty => exact ⟨x,hx,by simp [Actual]⟩
  | @insert t _ _ _ ih =>
    obtain ⟨y,hy,ay⟩ := ih
    have i := promote_improves t.r y (t.f ∘ draw)
    refine ⟨_,hy.improve i,?_⟩
    rintro u (rfl|hu)
    · exact promote_sees _ hy.low _
    · exact ay.improve i u hu

lemma fix_near (T : Tape b.slots) (hq : Q.Finite) (hd : 0 ≤ δ)
    {ε} (he : 0 < ε) :
    ∃ η > 0, ∀ H (x : T.Space B), Ready B b H x T.draw → Near x T.draw Q η →
      ∃ y : T.Space B, Ready B b H y T.draw ∧ Actual y T.draw Q ∧
        cost δ y ≤ cost δ x + ε := by
  obtain ⟨η,hη,r⟩ := repair hq.toFinset.toList hd he
  simp only [Finset.mem_toList,Finite.mem_toFinset] at r
  refine ⟨η,hη,fun H x hx n => ?_⟩
  obtain ⟨y,i,a,_,c⟩ := r _ _ _ _ hx.low n
  exact ⟨y,hx.improve i,a,c⟩

omit [FiniteAPI B.geo] in
lemma zero_empty (T : Tape (⊥ : Board).slots) :
    Ready B ⊥ 0 (0 : T.Space B) T.draw :=
  ⟨le_rfl,low_zero _ _,by simp [rear_bot, Actual]⟩

variable [TransportAPI B]

lemma pays_nonneg (hd : 0 ≤ δ) : ∀ z ∈ pays δ C, 0 ≤ z := by
  rintro _ ⟨_,T,_,_,_,_,_,hx,_,rfl⟩
  let U := (⊥ : Board).tape
  obtain ⟨y,_,hy,cy⟩ := (TransportAPI.retract U T bot_le _).carry hd hx
  rw [base_bot, sub_zero] at cy
  exact (cap_anchor_zero ..).symm.trans_le
    ((fresh_le (sees_low hy.low U.A id) le_rfl hd).trans cy)

lemma nonneg (hd : 0 ≤ δ) (C : Ctx B) : 0 ≤ price δ C :=
  Real.sInf_nonneg (pays_nonneg hd)

lemma bound (hd : 0 ≤ δ) (T : Tape b.slots) (hq : Supported b.slots Q)
    (h : ∀ m, allTests B Q m → C m)
    {H} {x : T.Space B} (hx : Ready B b H x T.draw) (a : Actual x T.draw Q) :
    price δ C ≤ cost δ x - base B b H δ :=
  csInf_le ⟨0,pays_nonneg hd⟩ ⟨b,T,Q,hq,h,H,x,hx,a,rfl⟩

lemma top (hd : 0 ≤ δ) : price δ (fun _ : Model B => True) = 0 := by
  refine le_antisymm ?_ (nonneg hd _)
  simpa only [base_bot, sub_zero, cost_zero] using
    bound (C := fun _ : Model B => True) hd (⊥ : Board).tape Supported.empty
      (fun _ _ => trivial) (zero_empty _) (by simp [Actual])

lemma pays_nonempty (hC : UsesCtx S C) : (pays δ C).Nonempty := by
  obtain ⟨Q,hq,rfl⟩ := hC
  obtain ⟨b,hb⟩ := hq.eventually_board.exists

  obtain ⟨x,_,hx,_⟩ := (TransportAPI.lift (⊥ : Board).tape b.tape bot_le le_rfl).carry
    (le_refl 0) (zero_empty (B := B) _)
  obtain ⟨y,hy,ay⟩ := promote_all hx hb.finite
  exact ⟨_,b,b.tape,Q,hb,le_rfl,0,y,hy,ay,rfl⟩

lemma mono (hd : 0 ≤ δ) (hC : UsesCtx S C) (h : ∀ m, C m → D m) :
    price δ D ≤ price δ C := by
  apply le_csInf (pays_nonempty hC)
  rintro _ ⟨_,T,_,hq,hc,_,_,hx,a,rfl⟩
  exact bound hd T hq (hc.trans h) hx a

variable [B.OK] [TapAPI B]

lemma approx (hd : 0 ≤ δ) (T : Tape b.slots) (hq : Supported b.slots Q)
    (hC : UsesCtx S C) (h : ∀ m, C m → allTests B Q m)
    {ε} (he : 0 < ε) :
    ∀ᶠ H in atTop, ∃ x : T.Space B,
      Ready B b H x T.draw ∧ Actual x T.draw Q ∧
        cost δ x - base B b H δ ≤ price δ C + ε := by
  have lt : price δ C < price δ C + ε/2 := lt_add_of_pos_right _ (half_pos he)
  obtain ⟨_,⟨c,U,P,hp,pc,H₀,x,hx,ax,rfl⟩,cx⟩ := exists_lt_of_csInf_lt (pays_nonempty hC) lt
  let V := (b ⊔ c).tape
  obtain ⟨η,hη,fix⟩ := fix_near T hq.finite hd (half_pos he)
  obtain ⟨_,hq',ex⟩ := Export.near
    (hp.mono (Board.slots_mono le_sup_right)) (hq.mono (Board.slots_mono le_sup_left))
    (pc.trans h) hη
  filter_upwards [ex, eventually_ge_atTop H₀] with H ex le
  obtain ⟨y,xy,hy,cy⟩ := (TransportAPI.lift U V le_sup_right le).carry hd hx
  have ny := ex V.A y _ hy ((xy.actual hp ax).near hq'.le)
  obtain ⟨z,yz,hz,cz⟩ := (TransportAPI.retract T V le_sup_left H).carry hd hy
  obtain ⟨w,hw,aw,cw⟩ := fix H z hz (yz.near hq ny)
  exact ⟨w,hw,aw,by linarith only [cx,cy,cz,cw]⟩

lemma promote_price (hd : 0 ≤ δ) (hC : UsesCtx S C)
    {u r : Em B.geo A} (hu : Em.c B.geo A 0 ≤ u) (hr : u ≤ r)
    {f : Ω → A} {T} (hf : Uses T f)
    (earlier : ∀ m, C m → m.Read u f)
    (h : ∀ m, C m → m.Read r f → D m) :
    price δ D ≤ price δ C + (cap δ r - cap δ u) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨P,hp,cp⟩ := show UsesCtx S C from hC
  obtain ⟨b,hb,hf⟩ := (hp.eventually_board.and hf.eventually_board).exists
  obtain ⟨H,x,hx,ax,cx⟩ := (approx hd b.tape (hb.union (.singleton (test u f) hf)) hC
    (fun m hm => allTests_union.mpr ⟨cp ▸ hm, allTests_singleton.mpr (earlier m hm)⟩) he).exists
  have i := promote_improves r x (f ∘ b.tape.draw)
  have co := promote_cost (ax (test u f) (.inr rfl)) hu hr hd
  dsimp only [test] at co
  apply le_trans (bound hd b.tape (hb.union (.singleton (test r f) hf))
    (fun m hm => h m (cp.symm ▸ (allTests_union.mp hm).1)
      (allTests_singleton.mp (allTests_union.mp hm).2)) (hx.improve i) ?_)
  · linarith only [co,cx]
  · rintro t (ht | (rfl : t = _))
    · exact i.sees (ax t (.inl ht))
    · exact promote_sees r hx.low _

end Cost
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
