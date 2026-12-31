module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Repack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Sunlet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# One literal choice of eye at each width

At any admitted width choose a pure step tester of rank one.
The corresponding wire's plate is a literal repacking of a buoy:
marker ∪ tester, auxiliary unchanged by the repacking.
And on a single-card deck, if tester tokens are in high
batch, this gives a focal Pearl; thus `StepEye.literal`.
This works on single-term testers as specified in `StepEye`;
`sun_supply` ensures supply even at constant annual labels.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

open Tide Stereo Filter
set_option autoImplicit false

/-- Variant of `Edict.hasSunlet` (adapting that proof):
get it at the indicated lane and station batch. -/
def lead_sunlet {D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {w : Qty}
    {l} (o : Leading e.st.U e.st.K e.st.F l) {j}
    (d : Drawer e.st.U e.st.K e.st.F l e.roles (fun _ => e.st.batch) j)
    (h : e.st.F.White w) (y) :
    {s : e.Sunlet w y // ∀ᶠ i in e.st.U.f, ∀ t ∈ s.bag i,
      ∃ j, t.addr = (l i).addr e.st.batch j} := by
  let bag i := (l i).bar e.st.batch (j i) 0 w
  have bar := d.bar (Wallet.const o.1 (x:=0) (fun _ _ => rfl))
    (Wallet.const o.1 h.supports) (.of_forall fun _ => le_rfl) (.of_forall fun _ => h.nonneg)
  have u := bar.1
  have a := bar.2
  let x i := tUnit (M.N i)
  have v := (Batch.use_word bag x).symm ▸ (show Usage _ _ _ _ bag from u)
  refine ⟨⟨bag, fun _ => Lane.bar_steps, ⟨⟨⟨.const h.supports, v.toAllowed, ?_⟩, v,
    ⟨1, .of_forall fun _ => ((weight_word ..).trans (Bench.rank_unit _)).le⟩⟩, trivial⟩⟩, ?_⟩
  · filter_upwards [a] with i z j
    change deg (PIT.word (((Batch.word bag x) i).term j)) = _ ∧ _
    rw [Batch.word_term]
    exact ⟨rfl, z.2.trans (sub_zero _)⟩
  · exact a.mono fun _ z _ ht => ⟨_, Lane.cell_addr (z.1 ht)⟩

private lemma swell_reindex {M : Machine I} {s : PIT.Station I} {w m x y c}
    {a b : PIT.Batch M.N}
    (h : Swell M s w a x m c)
    (e : ∀ i, (a i).idx ≃ (b i).idx)
    (eqt : ∀ i j, (a i).term j = (b i).term (e i j))
    (yr : x =ᶠ[s.U.f] y) :
    Swell M s w b y m c := by
  have us : b.use = a.use := by
    funext i
    ext t
    simp only [Batch.use, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [← (e i).exists_congr_right]
    simp_rw [eqt]
  have wt : weight M b = weight M a := by
    funext i
    symm
    exact Fintype.sum_equiv (e i) _ _
      (fun j => congrArg (fun t => (M.bench i).rank (Atom.aux t)) (eqt i j))
  have d := h.marked
  refine ⟨⟨⟨d.approaches.congr yr, us.symm ▸ d.allowed, ?_⟩, us.symm ▸ d.regular, ?_, ?_⟩,
    h.white, by rw [wt]; exact h.mass⟩
  · filter_upwards [d.term, yr] with i t g
    intro j
    obtain ⟨k, rfl⟩ := (e i).surjective j
    change deg (PIT.word ((b i).term (e i k))) = _ ∧ _ = y i
    rw [← eqt, ← g]
    exact t k
  · filter_upwards [d.badge] with i hg
    refine ⟨?_, hg.2⟩
    intro j
    obtain ⟨k, rfl⟩ := (e i).surjective j
    exact eqt i k ▸ hg.1 k
  · change ∃ c, ∀ᶠ i in s.U.f, weight M b i * s.unit m i ≤ c
    rw [wt]
    exact d.mass

variable [Serre.Available.{0}] {F : Face} {c : Seal.Mode}
  {a : (f.bare U F m c).Scope} {w : Qty} {y : Idle}
  {p : (f.years I).Buttons} {r : ℕ → ℕ}

abbrev sun_eye (v : a.Allows w y) (s : (f.bare U F m c).edict.Sunlet w y) :
    a.Eye :=
  ⟨s.packet, s.rank, v⟩

/-- Witness a pure-step single-word tester
(in all years, degree as indicated; auxiliary arbitrary).
High: all step tokens eventually at batch ≥5. -/
structure StepEye (i : a.Eye) where
  bag : I → Tokens
  steps : ∀ j, (bag j).Steps
  idx : ∀ j, (i.p.val.box j).idx
  unique : ∀ j k, k = idx j
  degree : ∀ j, ((i.p.val.box j).term (idx j)).g = deg (bag j)
  high : ∀ᶠ j in U.f, ∀ t ∈ bag j, 5 ≤ t.addr.batch

/-- A pure-step tester in constant labels and identity auxiliary
(ordinary `Sunlet`) at high batch. -/
structure SunHigh (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I)
    (c : Seal.Mode) (w : Qty) (y : Idle) extends
    (f.bare U F m c).edict.Sunlet w y where
  high : ∀ᶠ j in U.f, ∀ t ∈ bag j, 5 ≤ t.addr.batch

def SunHigh.stepEye (s : SunHigh f U F m c w y) (v : a.Allows w y) :
    StepEye (sun_eye v s.toSunlet) where
  bag := s.bag
  steps := s.steps
  idx _ := ()
  unique _ _ := rfl
  degree _ := rfl
  high := s.high

def sunWith {l} (o : Leading U m.kit F l) (hw : F.White w)
    {j} (d : Drawer U m.kit F l (f.bare U F m c).edict.roles (fun _ => 5) j) :
    SunHigh f U F m c w y :=
  let s := lead_sunlet (e := (f.bare U F m c).edict) o d hw y
  ⟨s.1, s.2.mono fun _ z t ht => (z t ht).elim fun _ a => a.symm ▸ le_refl _⟩

theorem sun_supply (h : Primed U p r F m) (hw : F.White w) :
    Nonempty (SunHigh f U F m c w y) := by
  obtain ⟨_, age⟩ := h.age
  have o := age.decks.leading
  obtain ⟨j, d, _⟩ := age.scenery.rolesTest.drawer o.1 (o.2.mono fun _ z => z.has)
    (.const o.1 5) Spare.empty.roleSpare
  exact ⟨sunWith o hw d⟩

abbrev eyeBox (i : a.Eye) := ((f.bare U F m c).plate i.p).box

namespace StepEye

variable {i : a.Eye} (s : StepEye i)

abbrev key (j) : (eyeBox i j).idx := (((), ()), s.idx j)

lemma uniq (j) (k : (eyeBox i j).idx) : k = s.key j := by
  rcases k with ⟨⟨⟨⟩, ⟨⟩⟩, k⟩
  exact congrArg _ (s.unique j k)

/-- Repack as a buoy: the key term is the only term in each year. -/
def buoy : Buoy I f.K where
  mark := m.mark F
  bag j := (m.mark F j).word ∪ s.bag j
  fare := i.w
  aux j := ((eyeBox i j).term (s.key j)).aux

lemma grade (j) (k) : ((eyeBox i j).term k).g = deg (s.buoy.bag j) := by
  rw [s.uniq j k]
  change deg (m.mark F j).word + deg (∅ : Tokens) +
    ((i.p.val.box j).term (s.idx j)).g = deg ((m.mark F j).word ∪ s.bag j)
  rw [s.degree, deg_empty, add_zero,
    deg_union ((m.mark F j).disjoint_unmarked (s.steps j).unmarked).symm]

def rib : Rib (eyeBox i) (s.buoy.batch (f.harbor U m F)) :=
  fun j => {
    reindex := ⟨fun _ => (), fun _ => s.key j, fun _ => (s.uniq j _).symm, fun _ => rfl⟩
    degree := s.grade j
    iso := fun k => IsoA.ofEq (congrArg (fun v => ((eyeBox i j).term v).aux) (s.uniq j k))
  }

lemma term (j) (k) : (eyeBox i j).term k =
    (s.buoy.batch (f.harbor U m F) j).term ((s.rib j).reindex k) := by
  rw [s.uniq j k]
  exact congrArg (fun t => _root_.OAI.NumberTheory.Langlands.LatticeModifications.Atom.mk t ((eyeBox i j).term (s.key j)).aux) (s.grade j (s.key j))

open Hold

theorem wave (h : Primed U p r F m) :
    (fun j => (s.buoy.bag j).width) =ᶠ[U.f] ((f.bare U F m c).year i.p) ∧
    Wave (f.years I) U m F (s.buoy.batch (f.harbor U m F))
      i.w (fun j => (s.buoy.bag j).width) 1 := by
  have H : Wave (f.years I) U m F (eyeBox i) i.w ((f.bare U F m c).year i.p) 1 := by
    rw [← i.rank]
    exact (f.bare U F m c).wave h.staff i.p i.ok.live
  have H' := swell_reindex H (fun i => (s.rib i).reindex) s.term (EventuallyEq.refl _ _)
  have yr : (fun j => (s.buoy.bag j).width) =ᶠ[U.f] ((f.bare U F m c).year i.p) := by
    filter_upwards [H'.marked.term] with i hi
    have ht : (PIT.word (((s.buoy.batch (f.harbor U m F)) i).term ())).width = _ :=
      (hi _).2
    change (PIT.word (((Batch.word _ _) i).term ())).width = _ at ht
    rw [Batch.word_term] at ht
    exact ht
  exact ⟨yr, swell_reindex H _ s.term yr.symm⟩

omit [Serre.Available] in
private theorem wave_lit {b : Sticker I} {x}
    (wave : Swell (f.press m) (m.station U F) b.fare (Batch.word b.bag x)
      (fun i => (b.bag i).width) b.mark 1)
    (plain : ∀ i, (b.bag i).Plain)
    (steps : ∀ i, Tokens.Steps (b.bag i \ (b.mark i).word)) :
    b.Lit (m.station U F) := by
  have d := wave.marked
  have al := d.allowed
  have reg := d.regular
  change Allowed _ _ _ (Batch.word _ _).use at al
  change Station.Open _ (Batch.word _ _).use at reg
  rw [Batch.use_word] at al reg
  refine {
    white := wave.white
    width := d.toClear.near (le_refl _)
    allowed := al
    marked := ?_
    gate := d.badge.mono fun _ hh => hh.2.2
    trim := reg.spare
    plain := .of_forall plain
    forMark := d.badge.mono fun _ hh => hh.2.1
    strip := .of_forall steps
    roleSpare := reg.spare
  }
  filter_upwards [d.badge] with i hi
  refine ⟨?_, hi.2.1.1⟩
  rw [← Batch.word_term b.bag x i ()]
  exact hi.1 ()

variable {A : Card U}

theorem focal (h : Primed U p r F m) (d : m.decks {A} F) :
    s.buoy.toSticker.Focal (m.station U F) := by
  have lit : s.buoy.toSticker.Lit (m.station U F) := by
    apply wave_lit (s.wave h).2
    · exact fun i => (m.mark F i).plain.union (s.steps i).plain
    · intro i t ht
      have ⟨u, n⟩ := Finset.mem_sdiff.mp ht
      exact s.steps i t ((Finset.mem_union.mp u).resolve_left n)
  refine ⟨lit, ?_⟩
  change ∀ᶠ j in U.f, _
  have last := d.valid.last_mem d.nonempty
  filter_upwards [lit.allowed.valid, s.high, d.lane, d.kit] with j ok hi lane kit t ht
  rcases Finset.mem_union.mp ht with m | g
  · exact .inl (Marker.addr_of_mem m)
  refine .inr ⟨?_, hi t g⟩
  change _ = (m.roster.lane j).name
  rw [lane]
  have token : t ∈ (m.roster.kit j).tokens := ok ht
  rw [kit, Deck.tokens_iff] at token
  obtain ⟨b, hb, m⟩ := token
  rw [(Finset.mem_singleton.mp last).trans (Finset.mem_singleton.mp hb).symm]
  exact m.name

def literal (h : Primed U p r F m) (d : m.decks {A} F) : Literal i where
  endpoint := {
    toBuoy := s.buoy
    marked := rfl
    valid := by
      obtain ⟨_, cal, _⟩ := h.calories
      exact ⟨s.focal h d, cal.holds (s.wave h).2⟩
    wave := (s.wave h).2
  }
  fare := rfl
  year := (s.wave h).1
  rib := s.rib

end StepEye

variable [Db.Law] {i : a.Eye} (x : StarFinder f U F m c) (L : Literal i)

/-- Literal reading even annually: via the reindexing isos. -/
abbrev Literal.annual (j) : IsoA ((x.lens.wire i).rep j) (L.endpoint.slate.full.rep j) :=
  f.tight.bind.t.iso ((f.press m).reel j (L.rib j))

lemma Literal.wire_eq : (L.wire x).hom = (U.ranked _).map _ _ (fun j => (L.annual x j).hom) :=
  rfl
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
