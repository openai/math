module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Renew
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Dawn flights

Bare Age supports flights on all rays. We may issue them even through
an opening (before every valid marker). We may also require approval
alongside at larger palettes with the same Age policy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Emission Filter

variable {I : Type}

section

variable {M : Machine I} {s : Station I} {n : ℕ}

local instance {N : Ac.{0}} [Tensor N] (Y : N) : Nonempty (Spigot Y) :=
  ⟨⟨tUnit N, 0⟩⟩

lemma fit_panel {k : I → ℕ} {E : I → Tokens} {x : Qty} {b : Option ℕ}
    {word : ∀ i, Pin n (k i) → Tokens}
    (plan : ∀ᶠ i in s.U.f, Plan (s.K i) s.F x b (E i) (word i))
    (q : ∀ i, ButtonPass (M.R i))
    (ok : ∀ᶠ i in s.U.f, ∀ a,
      ∃ v, q i (word i a) v ∧ (M.bench i).rank v.carrier = 1) :
    ∃ P : ∀ i, Pump (M.R i) n (k i),
      (∀ i, (P i).word = word i) ∧ Materials s x b E P ∧

      ∀ᶠ i in s.U.f, ∀ a, q i _ ((P i).spark a ()) :=
  ⟨fun i => ⟨word i, fun _ _ => Classical.epsilon fun v => q i _ v ∧
      (M.bench i).rank v.carrier = 1⟩,
    fun _ => rfl, ⟨plan, ok.mono fun _ h a => (Classical.epsilon_spec (h a)).2⟩,
    ok.mono fun _ h a => (Classical.epsilon_spec (h a)).1⟩

/-- In front of every housed marker. -/
def Flight.First (φ : Flight M n) (s : Station I) :=
  ∀ᶠ i in s.U.f, ∀ m : Marker, m.word ⊆ (s.K i).tokens →
    (s.K i).Before (φ.all i) m.word

lemma Materials.first {k : I → ℕ} {E : I → Tokens} {x : Qty}
    {P : ∀ i, Pump (M.R i) n (k i)} (h : Materials s x none E P)
    {l : I → Lane} (o : Opening s.U s.K s.F l)
    {j} (hj : Supply.Pocket s.U l j)
    (cell : ∀ᶠ i in s.U.f, ∀ a, (P i).word a ⊆ (l i).cell 0 (j i)) :
    (fly k P).First s := by
  filter_upwards [cell, hj.le, o.2, h.plan] with i c le st pp m sm t ht
  obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨a, _, ht⟩ := Finset.mem_biUnion.mp ht
  exact st.before le (c a) ((pp.chip a).steps rfl).unmarked m sm t ht

def Flight.Bright (φ : Flight M n) (s : Station I) :=
  φ.First s ∧
    (∀ᶠ i in s.U.f, ∀ t ∈ φ.all i, t.addr.batch = 0) ∧
    (∀ᶠ i in s.U.f, (φ.all i).Steps)

lemma Materials.bright {k : I → ℕ} {E : I → Tokens} {x : Qty}
    {P : ∀ i, Pump (M.R i) n (k i)} (h : Materials s x none E P)
    {l : I → Lane} (o : Opening s.U s.K s.F l)
    {j} (hj : Supply.Pocket s.U l j)
    (cell : ∀ᶠ i in s.U.f, ∀ a, (P i).word a ⊆ (l i).cell 0 (j i)) :
    (fly k P).Bright s := by
  refine ⟨h.first o hj cell,?_,?_⟩
  · filter_upwards [cell] with i c t ht
    obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨a, _, ht⟩ := Finset.mem_biUnion.mp ht
    rw [Lane.cell_addr (c a ht)]; rfl
  · filter_upwards [h.plan] with i pp t ht
    obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨a, _, ht⟩ := Finset.mem_biUnion.mp ht
    exact (pp.chip a).steps rfl _ ht

end

variable {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {y : Years K T} {m : T.Records} {U : UFrame I}


variable {p : y.Buttons} {s : ℕ → ℕ} {F : Face} {r : Roles I}
  {x : Qty} {n : ℕ} {k : I → ℕ} {E : I → Tokens}

lemma Materials.dry {P : ∀ i, Pump ((y.machine m).R i) (x.height s + 1) (k i)}
    (h : Materials (m.station U F) x none E P) (sun : y.HighSun U p s m F)
    (hx : F.Sunray x) (l : Lanelet (m.station U F) r E)
    (g : Tendsto k U.f atTop)
    (ok : ∀ᶠ i in U.f, ∀ a, p i (m i) _ ((P i).spark a ())) :
    (dry (m.station U F) (y.viewer m)).Works x 0 (fly k P) := by
  refine ⟨⟨hx, rfl⟩, h.valid hx.supports hx.nonneg l, ?_⟩
  have sl := h.slice l (sun _ hx).axis (ok.mono fun _ p _ => p)
  have lic := (sun _ hx).license E { l.toUsage with roles := .of_forall fun _ _ _ => trivial }
    k g 1 one_pos _ sl
  have eq : x.path 1 = fare I x (0 : Idle) := by
    change Entry.mk (1 • x) _ _ = _
    simp [fare]
  dsimp only at lic
  rw [eq] at lic
  exact lic

lemma Materials.larger {P : ∀ i, Pump ((y.machine m).R i) n (k i)}
    (h : Materials (m.station U F) x none E P) {G} (s : F ⊆ G) :
    Materials (m.station U G) x none E P :=
  ⟨h.plan.mono fun _ p => ⟨fun a =>
    { p.chip a with fits := (p.chip a).fits.enlarge s, batch := by simp }, p.disj⟩, h.rank⟩


lemma bright_dawn {d : Deck U} (age : y.Age U p s d F m)
    (hx : F.Sunray x) (many : ManyRoles U r) {A} (spare : RoleSpare U A) :
    ∃ φ : Flight (y.machine m) (x.height s + 1),
      (dry (m.station U F) (y.viewer m)).Works x 0 φ ∧
      φ.Bright (m.station U F) ∧ φ.Free U r A ∧
      ∀ G, F ⊆ G → y.HighSun U p s m G →
        (dry (m.station U G) (y.viewer m)).Works x 0 φ := by
  obtain ⟨l, o⟩ := age.decks.wellStocked.has_opening
  obtain ⟨j, reach, fresh⟩ := Blueprint.fresh_reaches o.1
    (o.2.mono fun _ h => h.has) many spare
  let b : Blueprint := ⟨x.height s + 1, x, none⟩
  let k i := b.cap (l i).n
  have g : Tendsto k U.f atTop := b.tendsto_cap.comp o.1
  have hk := (g.eventually (eventually_ge_atTop 1)).and
    (.of_forall fun i => le_refl (k i))
  have l := reach.lanelet (s := m.station U F) b
  have plan := reach.plan (p := b) hx.supports hx.nonneg hk
  obtain ⟨P, pw, h, ok⟩ := fit_panel (s := m.station U F) (M := y.machine m)
    plan (fun i => p i (m i)) (by
      filter_upwards [plan, age.stocks, age.sound] with i plan st so a
      obtain ⟨v, u⟩ := st.stock _ so _ (plan.chip a).legal ((plan.chip a).steps rfl)
      exact ⟨v, u, st.rank _ so _ (plan.chip a).legal _ u⟩)

  refine ⟨_, h.dry age.sun hx l g ok, h.bright o reach.pocket ?_,
    h.free l (fresh.mono fun _ h => h b), fun G sub sun => ?_⟩
  · filter_upwards [reach.cell (p := b) hx.supports hx.nonneg hk] with i a
    rw [pw]; exact a
  · exact (h.larger sub).dry sun (hx.mono sub)
      (r := r) { l with fits := l.fits.mono fun _ t => t.enlarge sub } g ok

lemma dawn {d : Deck U} (age : y.Age U p s d F m)
    (hx : F.Sunray x) (many : ManyRoles U r) {A} (spare : RoleSpare U A) :
    ∃ φ : Flight (y.machine m) (x.height s + 1),
      (dry (m.station U F) (y.viewer m)).Works x 0 φ ∧
      φ.First (m.station U F) ∧ φ.Free U r A ∧
      ∀ G, F ⊆ G → y.HighSun U p s m G →
        (dry (m.station U G) (y.viewer m)).Works x 0 φ := by
  obtain ⟨_,w,a,b⟩ := bright_dawn age hx many spare
  exact ⟨_,w,a.1,b⟩

lemma dawn_abundance {d : Deck U} (age : y.Age U p s d F m) :
    Abundance U (dry (m.station U F) (y.viewer m)) := by
  rintro x b ⟨hx, rfl⟩ r many A sp
  obtain ⟨φ, ⟨-, h⟩, -, f, -⟩ := dawn age hx many sp
  exact ⟨_, φ, h, f, trivial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
