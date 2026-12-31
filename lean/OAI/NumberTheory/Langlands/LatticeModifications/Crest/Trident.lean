module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Upstairs
public import OAI.NumberTheory.Langlands.UFrame.EpochBind
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Restock
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Focus

/-!
# Testing on three lanes

The upstairs upgrade through a bridge lane. Given a common room, use a ticket
on its first lane. For comparison with years `i`, choose an auxiliary fresh
singleton (same shape in every inner limit). On the combined frame take:

* `l` the first lane from the old frame,
* `r` the singleton from the auxiliary frame,
* `m` a bridge with design timing of `l` and microscopic regime timing of `r`.

Rooms `{l,m}` and `{m,r}` are valid (not necessarily `{l,r}`). Thus if the
singleton's tickets cash out, and cashing out transfers between tickets in
either room, we can return a successful ticket in the old room. Only very
tidy tickets are ever needed.

This proves `KH.UpstairsLaw` and a variant for upgrading the width spends of
joint receipts.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Supply PIT Filter
open scoped Topology
open KH (Tier hall letters)

@[expose] section

variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- A convenient supply tier: tidy enough to give focal stickers. -/
structure Gilt (d : Deck U) (f : Face) (b : ℕ) (x : Qty)
    (A : I → Tokens) (m : I → Marker) : Prop extends
    OrdMark (hall d f b) x A m where
  exact_width : ∀ᶠ i in U.f, (A i).width = x
  exact_batch : ∀ᶠ i in U.f, (m i).addr.batch = b
  exact_for : ∀ᶠ i in U.f, (m i).For f
  strip : ∀ᶠ i in U.f, Tokens.Steps (A i \ (m i).word)
  same : ∀ᶠ i in U.f, ∀ t ∈ A i, t.addr = (m i).addr

/-- Only two kinds of room epochs are encountered. Their projection
records either the old epoch or a single year. -/
def Echo (π : J → I) (E : U.Epoch) (E' : V.Epoch) :=
  UFrame.Epoch.Traces π E E' ∨ ∀ j, ∀ᶠ j' in (E'.inn j).f, π j' = π j

/-- A price unaffected by extra lanes in its room. -/
def Stable (fee : I → Tray → Tokens → ℝ) :=
  ∀ i, ∀ ⦃T T' : Tray⦄, T ⊆ T' → T'.Names →
    ∀ A ⊆ T.kit.tokens, fee i T A = fee i T' A

variable {F f : Face} {d : Deck U} {b : ℕ} {x : Qty}

theorem letters_stable {T T' : Tray} (s : T ⊆ T') (n : T'.Names)
    {A : Tokens} (a : A ⊆ T.kit.tokens) :
    letters T A = letters T' A := by
  unfold letters
  rw [← Tray.base_eq n s a]
  refine Badges.withZoom_congr fun _ ha => ?_
  obtain ⟨p, hp, hb⟩ := Finset.mem_biUnion.mp ((n.mono s).base_sub a ha)
  simp only [Tray.badgeZoom, Tray.zoom, (Ticket.badge_spec hb).1, n.lookup (s hp),
    (n.mono s).lookup hp]

/-- Exactly struck stock, by using an auxiliary gate one higher. -/
theorem gilt_exists (v : d.Valid) (n : d.Nonempty) (c : d.Covers f)
    (nf : f.Nonempty) (b : ℕ) (w : f.White x) : ∃ A m, Gilt d f b x A m := by
  let s : Station I := { hall d f (b+1) with starts := fun i => (d.kit i).Struck f b }
  have rf : s.Refills := Station.refills_struck (v.daybreak c n)
    (Nat.lt_succ_self b) (Eventually.of_forall fun _ _ => id) (fun _ => id)
  obtain ⟨A, spare, st, -⟩ := rf x w.supports w.nonneg _ Buffered.empty
  let P (i : I) (m : Marker) :=
    (d.kit i).Marked (A i) m ∧ m.For f ∧ m.addr.batch = b ∧
    Tokens.Steps (A i \ m.word)
  let m i := Classical.epsilon (P i)
  have e : ∀ᶠ i in U.f, P i (m i) :=
    st.terms.mono fun _ hi => Classical.epsilon_spec hi.2
  have h : ∀ᶠ i in U.f, (A i).width = x := st.width
  have r : (hall d f b).Retune :=
    ⟨v.tuned c,v.inflating,nf,Station.byAddress_spare _ rfl⟩
  suffices g : Mark (hall d f b) x A m by
    obtain ⟨B,hb,ex,wb⟩ := Stereo.ammo_exact r rfl g (e.mono fun _ hi => hi.2.1.2.1)
    exact ⟨B,m,hb.toOrdMark,(wb.and h).mono fun _ hi => hi.1.trans hi.2,
      e.mono (fun _ hi => hi.2.2.1),hb.forMark,hb.strip,ex⟩
  refine {
    white := w
    width := ?_
    allowed := st.allowed
    marked := e.mono fun _ hi => ⟨hi.1,hi.2.1.1⟩
    gate := e.mono fun _ hi _ => hi.2.2.1.ge
    trim := spare }
  refine ⟨w.supports, h.mono fun _ hi => hi.symm ▸ w.supports,
    h.mono fun _ hi => hi.ge, fun k ε pos => h.mono fun i hi => ?_⟩
  show (A i).width k ≤ x k + 0 + ε
  simpa [hi] using (le_add_of_nonneg_right pos.le : x k ≤ x k + ε)

theorem Gilt.takes {A : I → Tokens} {m : I → Marker}
    (a : Gilt d f b x A m) {d' : Deck V}
    {π : J → I} (p : Tendsto π V.f U.f) (v : d'.Valid)
    (inc : ∀ j, d.tray (π j) ⊆ d'.tray j) :
    Gilt d' f b x (A ∘ π) (m ∘ π) := by
  have k j : d.kit (π j) ≤ d'.kit j :=
    Tray.kit_mono (v.tray_names j) (inc j)
  refine {
    white := a.white
    allowed := ⟨(p.eventually a.allowed.valid).mono fun j hj => hj.trans (k j).1,
      p.eventually a.allowed.fits⟩
    width := ⟨a.width.supports, p.eventually a.width.current, p.eventually a.width.le,
      fun _ _ h => p.eventually (a.width.upper _ _ h)⟩
    marked := (p.eventually (a.allowed.valid.and a.marked)).mono fun j hj =>
      ⟨(Kit.marked_iff (k j) hj.1).mp hj.2.1,hj.2.2⟩
    gate := p.eventually a.gate
    trim := ?_
    plain := p.eventually a.plain
    exact_width := p.eventually a.exact_width
    exact_batch := p.eventually a.exact_batch
    exact_for := p.eventually a.exact_for
    strip := p.eventually a.strip
    same := p.eventually a.same }
  obtain ⟨g,t,h⟩ := a.trim
  exact ⟨g,t,p.eventually h⟩

/-- Transfer cash along the trident.
`β` is a defect (target limit zero). For the fresh test only singleton
decks of full shape are needed. -/
theorem trident (hd : d.Under F) (cd : d.Covers f) (nf : f.Nonempty) (w : f.White x)
    (b : ℕ) {β : I → Tray → Tokens → ℝ} (s : Stable β)
    (fresh : ∀ᶠ i in U.f, ∀ {J : Type} {V : UFrame J} (e : Deck V),
      e.Under F → e.Covers f → e.card = 1 → e.Covers F →
      ∀ {A m}, Gilt e f b x A m →
        Tendsto (fun j => β i (e.tray j) (A j)) V.f (𝓝 0))
    (switch : ∀ {J : Type} {V : UFrame J} (e : Deck V),
      e.Under F → e.Covers f →
      ∀ π : J → I, Tendsto π V.f U.f → (∀ z ∈ e, Echo π d.epoch z.tempo.regime.lo) →
      ∀ {A m B m'}, Gilt e f b x A m → Gilt e f b x B m' →
        Tendsto (fun j => β (π j) (e.tray j) (A j)) V.f (𝓝 0) →
        Tendsto (fun j => β (π j) (e.tray j) (B j)) V.f (𝓝 0)) :
    ∃ A m, Gilt d f b x A m ∧
      Tendsto (fun i => β i (d.tray i) (A i)) U.f (𝓝 0) := by
  classical
  let J := (_ : I) × I
  let V := U.bindConst U
  let π : J → I := Sigma.fst
  let ρ : J → I := fun p => p.2
  have p : Tendsto π V.f U.f := (U.bindFst (fun _ => U)).tendsto
  let cash (e : Deck V) (A : J → Tokens) : Prop :=
    Tendsto (fun j => β (π j) (e.tray j) (A j)) V.f (𝓝 0)
  have enlarge {e e' : Deck V} (v : e'.Valid) (h : e ⊆ e') {A m}
      (g : Gilt e f b x A m) :
      Gilt e' f b x A m ∧ (cash e A ↔ cash e' A) :=
    ⟨g.takes tendsto_id v (Deck.tray_mono h), tendsto_congr' <|
      g.allowed.valid.mono fun j hj =>
        s (π j) (Deck.tray_mono h j) (v.tray_names j) _ hj⟩
  let qualified (z : Card V) := z.tempo.Valid ∧
    f ⊆ z.shape ∧ z.shape ⊆ F ∧ z.shape.Nonempty ∧ Echo π d.epoch z.tempo.regime.lo
  have hop {a r : Card V} (ha : qualified a) (hr : qualified r)
      (sh : a.shape ⊆ r.shape) (n : a.name ≠ r.name)
      (st : a.tempo.Step r.tempo)
      {A m B k} (ga : Gilt {a} f b x A m) (gr : Gilt {r} f b x B k) :
      cash {r} B → cash {a} A := by
    let e : Deck V := {a,r}
    have v : e.Valid := Deck.valid_pair ha.1 hr.1 st sh n
    have q : ∀ z ∈ e, qualified z := by simpa [e] using And.intro ha hr
    have u : e.Under F := ⟨v, ⟨a, by simp [e]⟩, fun z h => (q z h).2.2.2.1,
      fun z h => (q z h).2.2.1⟩
    have ha' := enlarge v (by simp [e]) ga
    have hr' := enlarge v (by simp [e]) gr
    intro hr
    exact ha'.2.mpr (switch e u (fun z h => (q z h).2.1) π p
      (fun z h => (q z h).2.2.2.2) hr'.1 ha'.1 (hr'.2.mp hr))
  -- Outer lane and chosen old ticket
  let a := d.first
  have ad := hd.valid.first_mem hd.nonempty
  have atempo : a.tempo.Valid := hd.valid.tempo _ ad
  let L : Card V := a.left (fun _ => U)
  have hL : qualified L :=
    ⟨(atempo.sync_left _).right, cd _ ad, hd.sub _ ad, hd.shape _ ad,
      .inl (atempo.sync_left _).traces⟩
  have conf := hd.covered cd
  have size : F.Nonempty := (hd.shape _ ad).mono (hd.sub _ ad)
  have ainc : ({a} : Deck U) ⊆ d := Finset.singleton_subset_iff.mpr ad
  obtain ⟨A,m,ga⟩ := gilt_exists (hd.valid.sub ainc) (Finset.singleton_nonempty _)
    (fun z h => cd z (ainc h)) nf b w
  refine ⟨A,m, ga.takes tendsto_id hd.valid (Deck.tray_mono ainc), ?_⟩
  suffices Tendsto (fun i => β i (Deck.tray {a} i) (A i)) U.f (𝓝 0) from
    this.congr' (ga.allowed.valid.mono fun i hi =>
      s i (Deck.tray_mono ainc i) (hd.valid.tray_names i) _ hi)
  have tl j : Deck.tray {a} (π j) = Deck.tray {L} j := by
    rw [Deck.tray, Deck.tray, Finset.image_singleton, Finset.image_singleton]; rfl
  have gl := ga.takes p (Deck.valid_singleton _ hL.1) (fun j => (tl j).le)
  suffices cash {L} (A ∘ π) by
    intro o ho
    obtain t := (U.eventually_bind).mp (this ho)
    exact t.mono fun i hi => by
      obtain ⟨k,hk⟩ := hi.exists
      show β i (Deck.tray {a} (π ⟨i,k⟩)) (A i) ∈ o
      rwa [tl]
  -- Fresh lane, shape F
  let r : Card U := ⟨a.tempo, F, a.name⟩
  let R := r.right U
  have rtempo : r.tempo.Valid := atempo
  have hR : qualified R := by
    refine ⟨rtempo.play (U.rightPlayback U),conf,le_refl _,size,.inr fun j => ?_⟩
    let W := r.tempo.regime.lo.inn j.2
    exact show ∀ᶠ _ in W.f, j.1 = j.1 from Eventually.of_forall fun _ => rfl
  have ru : Deck.Under {r} F :=
    ⟨Deck.valid_singleton r rtempo, Finset.singleton_nonempty _,
      by simpa using (show r.shape.Nonempty from size),
      by simpa using (show r.shape ⊆ F from le_refl _)⟩
  have rc : Deck.Covers {r} f := by simpa [Deck.Covers] using (show f ⊆ r.shape from conf)
  obtain ⟨B,m',gr⟩ := gilt_exists ru.valid ru.nonempty rc nf b w
  have tr j : Deck.tray {r} (ρ j) = Deck.tray {R} j := by
    rw [Deck.tray, Deck.tray, Finset.image_singleton, Finset.image_singleton]; rfl
  have p' : Tendsto ρ V.f U.f := (U.rightPlayback U).r.tendsto
  have gr' := gr.takes p' (Deck.valid_singleton _ hR.1) (fun j => (tr j).le)
  have right : cash {R} (B ∘ ρ) := by
    intro o ho
    apply (U.eventually_bind).mpr
    refine fresh.mono fun i h => ?_
    have cf : Deck.Covers {r} F := by simp [Deck.Covers,r]
    refine ((h {r} ru rc (by simp) cf gr).eventually ho).mono fun k hk => ?_
    show β i (Deck.tray {R} ⟨i,k⟩) (B k) ∈ o
    rw [← tr]
    exact hk
  -- Bridge, named away from either companion
  let M : Card V := ⟨⟨L.tempo.design,R.tempo.regime⟩, F, a.name + 1⟩
  have lr : L.tempo ≤ R.tempo := Tempo.left_le_right atempo rtempo
  have hM : qualified M :=
    ⟨⟨hL.1.design,hR.1.regime,hL.1.separated.trans (Tick.lo_le lr.2)⟩,
      conf,le_refl _,size,hR.2.2.2.2⟩
  obtain ⟨_,_,gm⟩ := gilt_exists (Deck.valid_singleton _ hM.1) (Finset.singleton_nonempty _)
    (fun z h => (Finset.mem_singleton.mp h).symm ▸ hM.2.1) nf b w
  have n : a.name ≠ a.name + 1 := Nat.succ_ne_self _ |>.symm
  apply hop hL hM (hd.sub _ ad) n ⟨⟨le_rfl,lr.2⟩,hL.1.separated⟩ gl gm
  exact hop hM hR (le_refl _) n.symm ⟨⟨lr.1,le_rfl⟩,hR.1.separated⟩ gm gr' right

/-- Upstairs principle (ordinary KH form). -/
theorem upstairsLaw : KH.UpstairsLaw := by
  intro I U F f x b fee nf fresh sw d hd c _ _ h
  let β i T A := fee i (letters T A)
  have s : Stable β := fun _ _ _ h n _ a => congrArg _ (letters_stable h n a)
  obtain ⟨_,_,g,p⟩ := trident hd c nf h.white b s
    (fresh.mono fun _ q _ _ e u v t _ _ _ a => q e u v t a.toOrdMark)
    (fun e u v π p _ _ _ _ _ a b => sw e u v π p a.toOrdMark b.toOrdMark)
  exact sw d hd c id tendsto_id g.toOrdMark h p

end

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
