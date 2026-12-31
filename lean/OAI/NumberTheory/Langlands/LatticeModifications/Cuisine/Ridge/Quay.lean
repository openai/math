module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Copies
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint.Fuel
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint.Tailor
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak

/-!
# Home berth for issuing a panel; functorial choices

Make one choice of near-boundary fresh cell on a daybreak lane of the home
era. This supports arbitrarily long launches (intra-panel k diverging up
to blueprint cap on the lane). A simple eventually predicate on the sequence
of chosen cells suffices to maintain eligibility. This predicate is preserved
under replication, enlargement and sampling. In particular growth of lane
size upon sampling follows from local inflation even though generic divergence
does not restrict through an ultrafilter sum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

/-- One year, one cell given a batch. -/
structure Berth where
  l : Lane
  j : ℕ

def Berth.cell (b : Berth) (batch : ℕ) : Tokens := b.l.cell batch b.j

variable {I J : Type}

structure Moor (U : UFrame I) (K : I → Kit) (F : Face) (b : I → Berth) : Prop where
  has : ∀ᶠ i in U.f, (K i).Has F (b i).l
  spare : Supply.Pocket U (fun i => (b i).l) (fun i => (b i).j)

variable {U : UFrame I} {K : I → Kit} {F : Face} {b : I → Berth}

lemma Moor.transfer (h : Moor U K F b) {V : UFrame J} {L : J → Kit} {f : J → I}
    (hf : Tendsto f V.f U.f) (e : ∀ᶠ j in V.f, (K (f j)).tokens ⊆ (L j).tokens) :
    Moor V L F (b ∘ f) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.eventually h.has,e] with j a c
    exact ⟨a.1.trans c, a.2⟩
  · obtain ⟨g,d,h⟩ := h.spare
    exact ⟨g,d,hf.eventually h⟩

lemma Moor.sample (h : Moor U K F b)
    {W : UFrame J} {L : J → Type} {V : ∀ j, UFrame (L j)}
    (π : (W.bind V).Reindex U) :
    ∀ᶠ j in W.f, Moor (V j) (fun k => K (π ⟨j,k⟩)) F (fun k => b (π ⟨j,k⟩)) := by
  obtain ⟨g,d,a⟩ := h.spare
  filter_upwards [W.eventually_bind.mp (π.tendsto.eventually h.has),
    W.eventually_bind.mp (π.tendsto.eventually a)] with j hj aj
  exact ⟨hj, g,d,aj⟩

lemma Moor.reaches (h : Moor U K F b) (ne : F.Nonempty) (i : Inflating U K) :
    Blueprint.Reaches U K F (fun i => (b i).l) (fun _ => Set.univ) (fun i => (b i).j) := by
  refine ⟨?_, h.has, h.spare, .of_forall fun _ => trivial⟩
  obtain ⟨c,hc⟩ := ne
  apply tendsto_atTop.2
  intro m
  filter_upwards [h.has, i m] with t a g
  apply g ((b t).l.step 0 0 c 0)
  apply a.1
  apply Lane.cell_subset (b:=0) (j:=0) (Nat.zero_le _) (Nat.zero_le _)
  refine Lane.mem_cell_iff.mpr (.inl (.inl ⟨c,a.2 hc,0,mul_pos ?_ (Nat.factorial_pos _),rfl⟩))
  unfold Lane.capacity
  omega

variable {M : Machine I}

def AtBerth (U : UFrame I) (b : I → Berth) (batch : ℕ)
    {n : ℕ} (φ : Flight M n) : Prop :=
  ∀ᶠ i in U.f, φ.all i ⊆ (b i).cell batch

lemma berth (s : Station I) (hs : ∃ l, Daybreak s.U s.K F l)
    {batch} (low : batch < s.batch)
    {r A} (hr : ManyRoles s.U r) (ha : RoleSpare s.U A) :
    ∃ b, Moor s.U s.K F b ∧ ∀ {M : Machine I} {n : ℕ} {φ : Flight M n},
      AtBerth s.U b batch φ → Tide.Early s φ ∧ φ.Free s.U r A := by
  obtain ⟨l,h⟩ := hs
  obtain ⟨j,d,a⟩ := hr.drawer h.growing h.has (Supply.Pocket.const h.growing batch) ha
  refine ⟨fun i => ⟨l i,j i⟩, ⟨d.lane,d.role⟩, ?_⟩
  intro M n φ hb
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · filter_upwards [hb] with i u t ht
    rw [Lane.cell_addr (u ht)]
    exact low
  · filter_upwards [hb,h.breaks] with i u br m hm gm t ht x hx
    rw [Kit.score,Kit.score,Lane.cell_addr (u ht)]
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact .inl (br _ (hm hx) _ (by rw [Marker.addr_of_mem hx]; exact low.trans_le gm) _)
  · filter_upwards [hb,a] with i u a using a.mono_right u
  · filter_upwards [hb,d.roles] with i u r t ht using r t (u ht)


/-- The plan shared between both stations. `stretch=true` requests a
factorial chip count diverging with lane capacity (for bare routes). -/
structure Skiff extends Blueprint where
  face : Face
  stretch : Bool

/-- Spark policy at the lot. -/
abbrev Policy (M : Machine I) := ∀ i, ButtonPass (M.R i)

namespace Skiff

variable (p : Skiff)

def k (b : Berth) := if p.stretch then p.cap b.l.n else 1

abbrev Pumps (M : Machine I) (b : I → Berth) := ∀ i, Pump (M.R i) p.n (p.k (b i))

def words (b : Berth) : Pin p.n (p.k b) → Tokens :=
  p.hose p.face b.l b.j (p.k b)

def stock (b : Berth) : Tokens :=
  p.reserve p.face b.l b.j

abbrev wash (P : p.Pumps M b) :=
  fly (fun i => p.k (b i)) P

/-- Only the seed/uniform properties; on a mooring this suffices
to recognise eligible motion via the Age or lease policy. -/
structure Washed (U : UFrame I) (q : Policy M) (P : p.Pumps M b) : Prop where
  words (i) : (P i).word = p.words (b i)
  ok : ∀ᶠ i in U.f, ∀ a, q i _ ((P i).spark a ())

/-- Preparation to receive at a mirrored berth. -/
def Receives (U : UFrame I) (K : I → Kit) (q : Policy M)
    (R : Flight M p.n → Prop) :=
  ∀ {b} {P : p.Pumps M b}, Moor U K p.face b → p.Washed U q P → R (p.wash P)

/-- Can issue a pump at any challenge, and it comes with the
uniform data needed upon mirroring. -/
def Seeds (s : Station I) (q : Policy M) (R : Flight M p.n → Prop) :=
  ∀ {r A}, ManyRoles s.U r → RoleSpare s.U A →
    ∃ b, ∃ P : p.Pumps M b,
      Moor s.U s.K p.face b ∧ p.Washed s.U q P ∧
      (∀ᶠ i in s.U.f, ∀ a, (P i).word a ⊆ (s.K i).tokens) ∧
      R (p.wash P) ∧ Tide.Early s (p.wash P) ∧ (p.wash P).Free s.U r A

/-- Conditions at the station on prescribed sparks for the plan. -/
structure Supplies (U : UFrame I) (K : I → Kit) (q : Policy M) : Prop where
  face : p.face.Nonempty
  supports : p.face.supports p.x
  nonneg : 0 ≤ p.x
  inflate : Inflating U K
  stocked : ∀ᶠ i in U.f, ∀ {b a},
    Forge.Chip p.x p.mark (K i) p.face (p.stock b) (p.k b) a →
    (∃ v, q i a v) ∧ ∀ v, q i a v → (M.bench i).rank v.carrier = 1

variable {p}

namespace Supplies

variable {q : Policy M}

private lemma hk (h : p.Supplies U K q) (mb : Moor U K p.face b) :
    ∀ᶠ i in U.f, 1 ≤ p.k (b i) ∧ p.k (b i) ≤ p.cap (b i).l.n := by
  have g := p.tendsto_cap.comp (mb.reaches h.face h.inflate).growing
  filter_upwards [g.eventually (eventually_ge_atTop 1)] with i a
  change 1 ≤ p.cap (b i).l.n at a
  rw [Skiff.k]
  split <;> simp [a]

private lemma plan (h : p.Supplies U K q) (mb : Moor U K p.face b) :
    ∀ᶠ i in U.f,
      Plan (K i) p.face p.x p.mark (p.stock (b i)) (p.words (b i)) :=
  (mb.reaches h.face h.inflate).plan h.supports h.nonneg (hk h mb)

lemma grows (h : p.Supplies U K q) (mb : Moor U K p.face b) (s : p.stretch) :
    Tendsto (fun i => p.k (b i)) U.f atTop := by
  simp only [Skiff.k,ite_eq_left s]
  exact p.tendsto_cap.comp (mb.reaches h.face h.inflate).growing

lemma lane (s : Station I) (f : s.F = p.face) (h : p.Supplies s.U s.K q)
    (mb : Moor s.U s.K p.face b) :
    Lanelet s (fun _ => Set.univ) (fun i => p.stock (b i)) := by
  have g := mb.reaches h.face h.inflate
  unfold stock
  rw [← f] at g ⊢
  exact g.lanelet _

lemma materials (s : Station I) (f : s.F = p.face) (h : p.Supplies s.U s.K q)
    (mb : Moor s.U s.K p.face b)
    {P : p.Pumps M b} (wp : p.Washed s.U q P) :
    Materials s p.x p.mark (fun i => p.stock (b i)) P := by
  have m : ∀ᶠ i in s.U.f, Plan (s.K i) p.face p.x p.mark (p.stock (b i)) (P i).word := by
    filter_upwards [h.plan mb] with i m
    rwa [wp.words]
  refine ⟨?_,?_⟩
  · rwa [f]
  · filter_upwards [m,h.stocked,wp.ok] with i m hs ok a
    exact (hs (m.chip a)).2 _ (ok _)

lemma seeds {s : Station I} (h : p.Supplies s.U s.K q)
    (day : ∃ l, Daybreak s.U s.K p.face l)
    (low : p.batch < s.batch) {R} (v : p.Receives s.U s.K q R) :
    p.Seeds s q R := by
  intro r A hr ha
  obtain ⟨b,mb,pick⟩ := berth s day low hr ha
  have m := h.plan mb
  obtain ⟨P,w,-,ok⟩ := fit_panel (s := {s with F := p.face}) (M:=M) m q (by
    filter_upwards [m,h.stocked] with i m hs a
    obtain ⟨v,o⟩ := (hs (m.chip a)).1
    exact ⟨_,o,(hs (m.chip a)).2 _ o⟩)
  have wp : p.Washed s.U q P := ⟨w,ok⟩
  refine ⟨b,P,mb,wp,?_,v mb wp,pick ?_⟩
  · filter_upwards [m] with i m a
    rw [w]
    exact (m.chip a).legal
  · filter_upwards [(mb.reaches h.face h.inflate).cell h.supports h.nonneg (hk h mb)] with i u t a
    obtain ⟨_,_,a⟩ := Finset.mem_biUnion.mp a
    obtain ⟨j,_,a⟩ := Finset.mem_biUnion.mp a
    rw [w] at a
    exact u j a

end Supplies
end Skiff
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
