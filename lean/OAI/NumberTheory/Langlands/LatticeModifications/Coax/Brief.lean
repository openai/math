module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunburst
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Epoch
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-!
# Budget for the canonical grids

Use `drum` at any Age station.
All tokens in the resulting wheel grid (all axes together; anchors too)
respect even the Last policy, hence the absolute-width budget.
No claim with such a budget on all the background stock or even
`reserve`. Rather: the packets and matrices can be read via this
inventory policy; see Coax reprinting.

Also for the pack recipe in general. For example, this includes
packs used on some paid stations: budget for grids *where first
built*. If then used on larger decks, multiple lanes might be involved;
not claiming Last there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax

open Supply Emission PIT Filter Touchdown Finset

private lemma stitch {p : Blueprint} {F l j K k} (o : p.Open F l j K k)
    {i} (t : i < p.size k) : p.stitch l j k i ⊆ mini l p.batch j :=
  (o.spool.single_subset t).trans
    (bar_sub (fun c => (o.spool.le c).trans (Nat.cast_le.mpr (by omega))))

private lemma chip {p : Blueprint} {F l j K k} (o : p.Open F l j K k)
    {i} (t : i < p.size k) : p.chipAt F l j k i ⊆ mini l p.batch j := by
  unfold Blueprint.chipAt
  split
  · refine union_subset (stitch o t) ?_
    intro _ h
    obtain ⟨_,m,rfl⟩ := Marker.mem_word.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨_, o.has.2 (Face.name_mem m),
      mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (t.trans_le o.size)))⟩)
  · exact stitch o t

variable {I σ : Type} {U : UFrame I}

section

variable {M : Machine I}

theorem pack_support
    {L : I → LoomPlan} {s : Station I} {r : Roles I}
    (sound : LoomPlan.Sound L s r)
    (p : Forge M) (a : s.F.supports p.x) (b : 0 ≤ p.x)
    {k} (lim : k ≤ᶠ[s.U.f] p.maxRef L) (t g) :
    ∀ᶠ i in s.U.f, (p.pack L t s.F g k).grid.whole i ⊆
      mini (L i).l p.blueprint.batch ((L i).j t) ∪
      mini (L i).l (p.blueprint.batch+1) ((L i).j t) := by
  let q := p.blueprint
  have e := sound.reaches t
  filter_upwards [e.growing.canSpool (q.n+1) a b, e.lane, e.pocket.le,
    (e.drawer q.batch).batch.le, lim]
    with i spool lane role bat limi
  have ck := Blueprint.cap_spec (p := q) limi
  have o : q.Open s.F (L i).l ((L i).j t) (s.K i) (k i) :=
    ⟨lane, bat, role, ck.2, spool _ ck.1⟩
  exact union_subset_union (biUnion_subset.mpr fun j _ =>
    chip o (q.index _ j).isLt) o.briefAnchor.1

theorem pack_budget
    {L : I → LoomPlan} {s : Station I} {r : Roles I}
    (sound : LoomPlan.Sound L s r)
    (lithe : Lithe s.U (fun i => (L i).l))
    (p : Forge M) (a : s.F.supports p.x) (b : 0 ≤ p.x)
    {k} (lim : k ≤ᶠ[s.U.f] p.maxRef L) (t g) :
    Budget s.U (fun i => (L i).l) (p.pack L t s.F g k).grid.whole := by
  let q := p.blueprint
  have e := sound.reaches t
  refine Budget.mono (Budget.union
    (budget_mini sound.grows lithe (e.drawer q.batch))
    (budget_mini sound.grows lithe (e.drawer (q.batch+1)))) ?_
  exact pack_support sound p a b lim t g

theorem wheel_budget [Finite σ] {p : σ → Forge M}
    {l} (z : Forge.Wheel p)
    (cost : ∀ a, Budget U l (z a).grid.whole) :
    Budget U l z.atlas.whole := by
  let := Fintype.ofFinite σ
  have sub (s : Finset σ) :
      Budget U l (fun i => s.biUnion fun a => (z a).grid.whole i) := by
    classical
    induction s using Finset.induction with
    | empty => simp only [biUnion_empty]; exact Budget.empty _ _
    | @insert a s _ h =>
      simp only [biUnion_insert]
      exact (cost a).union h
  refine (sub univ).mono (.of_forall fun i => ?_)
  dsimp only [Atlas.whole, Forge.Wheel.atlas]
  rw [Batch.use_unit, Finset.empty_union]

end

theorem change_budget {l l'} (h : l =ᶠ[U.f] l') {A}
    (b : Budget U l A) : Budget U l' A where
  lane := by
    filter_upwards [h,b.lane] with _ e k
    rwa [← e]
  cheap := by
    refine b.cheap.congr' ?_
    filter_upwards [h] with _ e; rw [e]

theorem change_lithe {l l'} (h : l =ᶠ[U.f] l')
    (b : Lithe U l) : Lithe U l' := by
  obtain ⟨k,b⟩ := b
  refine ⟨k, ?_⟩
  filter_upwards [h,b] with _ e k
  rwa [← e]


variable {T : Theme I} {K : Ac.{0}} [Tensor K] {x : Years K T}
variable [Finite σ] [Encodable σ]

theorem drumAt_budget {p : x.Buttons} {s d F m}
    (h : x.Age U p s d F m) {D : Daylot σ} (v : D.Ok F s)
    {r : Roles I} (many : ManyRoles U r) :
    Last d (x.drumAt p m D F r).atlas.whole := by
  let L i := LoomPlan.hireFrom (m.roster.lane i) (r i)
  have sound : LoomPlan.Sound L (m.station U F) r :=
    LoomPlan.hireFrom_sound h.decks.growing
      (h.decks.heading.2.mono fun _ h => h.has) many .zero
  have lithe := change_lithe h.decks.lane.symm (lithe_card _)
  apply change_budget h.decks.lane
  refine wheel_budget _ (fun a => ?_)
  exact pack_budget sound lithe (x.spokes p m D a) (v.sun a).supports (v.sun a).nonneg
    (.of_forall fun _ => le_rfl) _ _

theorem drum_budget {p : x.Buttons} {s d F m}
    (h : x.Age U p s d F m) {D : Daylot σ} (v : D.Ok F s) :
    Last d (x.drum p m D F).atlas.whole :=
  drumAt_budget h v h.basic.roles

end OAI.NumberTheory.Langlands.LatticeModifications.Coax
