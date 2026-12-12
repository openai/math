module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarZipper
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec

/-!
# Factorization of configurations through windows

A `CutDeck` is a deck (two-layer grammar) where local labels have already set up
a good partition into small parts. We want to perform surgery on whole parts,
modifying the numerical layer. Here we give the structural setup:

* A **descriptor** of one part is just a multiset of at most `cap` records.
  We require that these records can be laid out in a window: connected;
  `OpenLift` for the later surgery; boundary recognizable from socket keys;
  common part name realized at a leader vertex. Make fixed, arbitrary layout
  choices.
* Every structural configuration expands uniquely as a multiset of
  descriptors (and these are distinct).
* One can study such a configuration using an **exhibit**, where the parts
  are indexed and we have a wiring of their boundaries. The graph assembled
  from the chosen windows is a genuine realization of the configuration.
  In particular we get both quantitative bounds and a factorization of
  its numerical value.

The partitioning certificates are not external global choices. Any putative
assembly of part descriptions, as long as the outer sockets balance and the root
count is right, will already correspond to a genuine configuration, and will
already be its partition. No multiplicity or consistency correction is needed.

We then formalize the replacement step. A `Catalog` gives a finite list
of alternative windows per descriptor. We show how to build a new deck
representing all assemblies of the alternatives. Each new configuration
is uniquely an old configuration with one choice per part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function Window

/-- Deck decorated with a good partition. -/
structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own (r : R) (p : Port) : peer (sock r p).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (hv : toKnit.Valid x (Multiset.tab f))
      {G : Map V} (hm : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap

namespace CutDeck

variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)

def outer (s : Socket L.K) : Prop := L.peer s.1 ≠ L.peer s.2

theorem outer_iff {V : Type} {G : Map V} {f : V → L.R} (hm : G.Match (onPorts L.sock f))
    (d : Dart V) :
    L.outer (onPorts L.sock f d) ↔ L.part (f d.1) ≠ L.part (f (G.flip d).1) := by
  have : (onPorts L.sock f d).2 = (onPorts L.sock f (G.flip d)).1 :=
    congrArg Prod.fst (hm d).symm
  rw [outer, this, onPorts, onPorts, L.own, L.own]

/-- Layout of a part as a window. -/
structure Layout where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part (v : W.V) : L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term (v : W.V) : W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross (d : Dart W.V) : L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (onPorts L.sock row)
  lift : W.G.OpenLift (List.ofFn W.stub)
  pos : (∀ v, W.terminal v = none) → 0 < k

@[ext] structure Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows

variable {L}

namespace Desc

variable (d : L.Desc)

def layout : L.Layout := d.spec.choose

abbrev k := d.layout.k
abbrev W : Window b d.k := d.layout.W
abbrev row (v : d.W.V) : L.R := d.layout.row v

theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec

/-- Boundary sockets. -/
def edge (s : Fin d.k) := onPorts L.sock d.row (d.W.stub s)

abbrev rule (v : d.W.V) : LocalRule := L.rule (d.row v)

abbrev size := d.rows.card
abbrev terms := L.terms d.rows
abbrev mass (q : ℕ) := L.mass q d.rows
abbrev cost := L.cost d.rows

theorem card : Nat.card d.W.V = d.size := by
  rw [size, ← d.tab_row, Multiset.card_tab]

theorem small : d.size ≤ cap := d.card ▸ d.layout.small

theorem k_le : d.k ≤ 4 * d.size := by
  simpa [Nat.card_prod, d.card, mul_comm] using
    Nat.card_le_card_of_injective _ d.W.inj

theorem size_pos : 0 < d.size := d.card ▸ Nat.card_pos

theorem terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  rw [terms, Knit.terms_zero, ← d.tab_row]
  simp [W, row, d.layout.term]

theorem k_pos (h : d.terms = 0) : 0 < d.k :=
  d.layout.pos (d.terms_zero.mp h)

end Desc

variable (L) in
theorem card_desc : Nat.card L.Desc ≤ (Nat.card L.R + 1)^cap :=
  (finite_card_soup (fun _ _ => Desc.ext) Desc.small).2

instance : Finite L.Desc := (finite_card_soup (fun _ _ => Desc.ext) Desc.small).1

/-! ### Existence of decomposition -/

/-- Realize a single part as a descriptor. -/
theorem realize [HasOpenLift] {V : Type} [Finite V] {f : V → L.R}
    (hv : L.Valid x (Multiset.tab f)) (i : L.Id)
    (hi : ∃ v, L.part (f v) = i) :
    ∃ d : L.Desc, d.rows = Multiset.tab (fun v : {v // L.part (f v) = i} => f v.1) := by
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hp := (hv.sound rfl hm).2
  have cut := (L.guarantee hv hm).2
  let p (v : V) := L.part (f v) = i
  let H := G.induce p
  have conn : H.Preconn := cut.part i
  let g (v : Subtype p) := f v.1
  let S (d : Dart (Subtype p)) := ¬ p (G.flip (d.1,d.2)).1
  have fixed (d) (hd : S d) : H.flip d = d := G.induce_flip_of_neg _ _ hd
  obtain ⟨k,stub,inj,range,lift⟩ := HasOpenLift.order H conn S fixed
  have sep (v : Subtype p) (ht : L.terminal (g v) ≠ none) :
      p (G.flip (v,0)).1 := by
    rw [hp.stub v.1 ht]
    exact v.2
  obtain ⟨v,hv⟩ := hi
  let W : Window b k := {
    V := Subtype p
    finite := inferInstance
    nonempty := ⟨⟨v,hv⟩⟩
    G := H
    conn := conn
    stub := stub
    inj := inj
    fixed := fun s => fixed _ ((range _).mp ⟨_,rfl⟩)
    terminal := L.terminal ∘ g
    term_fixed := by
      intro u ht
      rw [show H = G.induce p from rfl, G.induce_flip_of_pos _ _ (sep u ht)]
      simp [hp.stub u.1 ht]
    sep := fun u ht h => (range _).mp h (sep u ht)
  }
  refine ⟨⟨Multiset.tab g, ⟨{
    k := k
    W := W
    row := g
    id := i
    part := fun u => u.2
    leader := ?_
    term := fun _ => rfl
    small := cut.small i
    cross := ?_
    inside := ?_
    lift := lift
    pos := ?_
  }, rfl⟩⟩, rfl⟩
  · obtain ⟨w,hw,hn⟩ := cut.leader v
    exact ⟨⟨w,hw.trans hv⟩, hn.trans hv⟩
  · rintro ⟨⟨u,hu⟩,j⟩
    refine (L.outer_iff hm (u,j)).trans (Iff.trans ?_ (range _).symm)
    change L.part (f u) ≠ _ ↔ L.part (f (G.flip (u,j)).1) ≠ i
    change L.part (f u) = i at hu
    rw [hu]
    exact ne_comm
  · rintro ⟨u,j⟩ hd
    have hn : p (G.flip (u.1,j)).1 := not_not.mp (fun h => hd ((range _).mpr h))
    dsimp only [W, H]
    rw [G.induce_flip_of_pos _ _ hn]
    exact hm (u.1,j)
  · intro he
    by_contra hk
    have all (w : V) : p w := (hp.preconn v w).induct hv (by
      intro u j hu
      by_contra hc
      obtain ⟨s,_⟩ := (range (⟨u,hu⟩,j)).mpr hc
      exact hk (Fin.pos s))
    obtain ⟨w,hw,_⟩ := hp.each ⟨0,L.pos⟩
    cases hw.symm.trans (he ⟨w,all w⟩)

/-- Flatten a multiset of descriptors. -/
def flat (p : Multiset L.Desc) := p.bind Desc.rows

theorem cover [HasOpenLift] (c : L.Cfg x) :
    ∃ p : Multiset L.Desc, flat p = c.rows := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  let pid (v : V) := L.part (f v)
  let I := Set.range pid
  choose d hd using fun i : I => realize hv i i.2
  let e : ((i : I) × {v // pid v = i}) ≃ V := {
    toFun p := p.2.1
    invFun v := ⟨⟨pid v, v,rfl⟩,⟨v,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨i,_⟩,⟨v,h⟩⟩
      change pid v = i at h
      subst i
      rfl
    right_inv _ := rfl
  }
  have : Finite I := Set.finite_range pid
  refine ⟨Multiset.tab d, ?_⟩
  change _ = Multiset.tab f
  rw [flat, Multiset.bind, Multiset.map_tab, funext hd, ← Multiset.tab_reindex e f,
    Multiset.tab_sigma (fun a => f (e a))]
  rfl

/-! ### Presenting an assembly -/

section

variable {I : Type} (d : I → L.Desc)

abbrev arity (i : I) := (d i).k

abbrev windows (i : I) : Window b (arity d i) := (d i).W

abbrev present (v : Vert (windows d)) : L.R := (d v.1).row v.2

theorem tab_present [Finite I] :
    Multiset.tab (present d) = flat (Multiset.tab d) := by
  rw [Multiset.tab_sigma, flat, Multiset.bind, Multiset.map_tab,
      ← funext (fun i => (d i).tab_row)]
  rfl

theorem terminal_present :
    L.terminal ∘ present d = terminals (windows d) :=
  funext fun v => (Desc.layout (d v.1)).term v.2 |>.symm

abbrev stubs (s : Stubs (arity d)) := (d s.1).edge s.2

theorem cross (i : I) (p : Dart (windows d i).V) :
    L.outer (onPorts L.sock (present d) (inc (windows d) i p)) ↔
      p ∈ Set.range (windows d i).stub :=
  (d i).layout.cross p

theorem glue_match {φ : Stubs (arity d) → Stubs (arity d)} (hinv : Involutive φ)
    (hφ : Fits φ (stubs d)) :
    (glue (windows d) φ hinv).Match (onPorts L.sock (present d)) :=
  (match_glue_iff ..).mpr ⟨fun i => (d i).layout.inside, hφ⟩

variable [Finite I]

theorem bal_flat :
    Bal L.sock (flat (Multiset.tab d)) ↔ InBal (Multiset.tab (stubs d)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    exact inBal_boundary (windows d) (s := onPorts L.sock (present d))
      L.outer (fun _ => ne_comm) (cross d) h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,glue_match d hinv hφ⟩

/-! ### Uniqueness of decomposition -/

theorem id_injective (hv : L.Valid x (flat (Multiset.tab d))) :
    Injective (fun i => (d i).layout.id) := by
  rw [← tab_present] at hv
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hinj := (L.guarantee hv hm).1
  intro i j he
  obtain ⟨u,hu⟩ := (d i).layout.leader
  obtain ⟨v,hv⟩ := (d j).layout.leader
  have : (⟨i,u⟩ : Vert (windows d)) = ⟨j,v⟩ := hinj ((hu.trans he).trans hv.symm)
  exact congrArg Sigma.fst this

theorem desc_injective (hv : L.Valid x (flat (Multiset.tab d))) : Injective d :=
  fun _ _ h => id_injective d hv (congrArg (fun d => d.layout.id) h)

open Classical in
private theorem filter_flat (hv : L.Valid x (flat (Multiset.tab d))) (i : I) :
    (flat (Multiset.tab d)).filter (fun r => L.part r = (d i).layout.id) = (d i).rows := by
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective
    (fun v => ⟨⟨i,v⟩,(d i).layout.part v⟩) ?_, fun _ => rfl⟩
  constructor
  · intro v w h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨j,v⟩,he⟩
    have : j = i := id_injective d hv (((d j).layout.part v).symm.trans he)
    subst j
    exact ⟨v,rfl⟩

end

open Classical in
private theorem mem_flat {p : Multiset L.Desc} (hv : L.Valid x (flat p)) (r : L.Desc) :
    r ∈ p ↔ (flat p).filter (fun a => L.part a = r.layout.id) = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.mem_tab]
  constructor
  · rintro ⟨i,rfl⟩
    exact filter_flat d hv i
  · intro he
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
    rw [← he, Multiset.mem_filter, ← tab_present, Multiset.mem_tab] at ha
    obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
    have : (d i).layout.id = r.layout.id := ((d i).layout.part v).symm.trans ha
    refine ⟨i,Desc.ext ?_⟩
    rw [← filter_flat d hv i, this, he]

theorem nodup {p : Multiset L.Desc} (hv : L.Valid x (flat p)) : p.Nodup := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  exact Multiset.nodup_tab.mpr (desc_injective d hv)

theorem unique {p q : Multiset L.Desc} (hv : L.Valid x (flat p))
    (he : flat p = flat q) : p = q := by
  have hq : L.Valid x (flat q) := he ▸ hv
  rw [Multiset.Nodup.ext (nodup hv) (nodup hq)]
  intro r
  rw [mem_flat hv, mem_flat hq, he]

/-! ### Exhibits -/

/-- A presentation by descriptors, together with wiring. -/
structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs (arity d) → Stubs (arity d)
  inv : Involutive φ
  fits : Fits φ (stubs d)

attribute [instance] Exhibit.finite

theorem exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty (L.Exhibit c) := by
  obtain ⟨p,hp⟩ := cover c
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp (hp.symm ▸ c.valid.bal))
  exact ⟨⟨I,d,hp,φ,hinv,hφ⟩⟩

namespace Exhibit

variable {c : L.Cfg x} (P : L.Exhibit c)

theorem valid : L.Valid x (flat (Multiset.tab P.d)) := P.rows.symm ▸ c.valid

theorem inj : Injective P.d := desc_injective P.d P.valid

theorem tab : Multiset.tab (present P.d) = c.rows :=
  (tab_present _).trans P.rows

theorem tab_unique {p : Multiset L.Desc} (hp : flat p = c.rows) :
    p = Multiset.tab P.d :=
  (unique P.valid (P.rows.trans hp.symm)).symm

abbrev disk : Map (Vert (windows P.d)) := glue (windows P.d) P.φ P.inv

theorem realized : P.disk.Match (onPorts L.sock (present P.d)) :=
  glue_match P.d P.inv P.fits

theorem panel : P.disk.Panel (terminals (windows P.d)) := by
  rw [← terminal_present]
  exact (c.valid.sound P.tab P.realized).2

theorem stubs_inj : Injective (stubs P.d) :=
  (c.valid.sock_inj P.tab).comp (embedStub_injective (windows P.d))

theorem size : ∑ i, (P.d i).size = c.rows.card := by
  rw [← P.rows, flat, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  rfl

theorem parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ (P.d i).size from (P.d i).size_pos)

theorem terms : ∑ i, (P.d i).terms = b := by
  refine Eq.trans ?_ c.valid.terms
  rw [← P.rows, flat, Knit.terms_bind, Multiset.map_tab, Multiset.sum_tab]

theorem mass (q : ℕ) : ∑ i, (P.d i).mass q = L.mass q c.rows := by
  rw [← P.rows, flat, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]

theorem cost : ∑ i, (P.d i).cost = L.cost c.rows := by
  rw [← P.rows, flat, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]

theorem bound [SparseGenus] : rate * ∑ i, (P.d i).k ≤ c.rows.card := by
  let pid := L.part ∘ present P.d
  have hcut := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2
  have hb := hcut.bound 0 P.panel.sparse
  rw [mul_zero, add_zero] at hb
  rw [← P.tab, Multiset.card_tab]
  suffices (∑ i, (P.d i).k) = P.disk.cross pid by
    rw [this]; exact hb
  obtain ⟨e,_⟩ := stub_bijective (windows P.d)
    (p := fun d => pid d.1 ≠ pid (P.disk.flip d).1)
    (fun i d => (L.outer_iff P.realized _).symm.trans (cross P.d i d))
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp [arity]

abbrev Data (l : ℕ) := Boundary P.φ l

theorem data_card (l : ℕ) :
    Fintype.card (P.Data l) ≤ 2^(2*l * ∑ i, (P.d i).k) :=
  Boundary.card ..

end Exhibit

def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ :=
  d.W.part d.rule

theorem Exhibit.weight {c : L.Cfg x} (P : L.Exhibit c) {l : ℕ}
    (hs : ∀ r, (L.rule r).Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, (P.d i).value (y.get i) :=
  deck_factor (windows P.d) L.toDeck P.inv c P.tab P.realized (fun v => hs (present P.d v))

/-! ## The catalog and its expansion in a new deck

A catalog lists alternative windows per descriptor, suitably decorated
(new local rules, new temperature, pay a charge once per window). All
alternatives are allowed independently.

The key result is `Catalog.equiv`: the configurations of our new deck
project onto a subset of old configurations; the fiber over *every*
old configuration, given an exhibit, is just the product of the alternative
lists. The weight of each new configuration factors over the same wiring.
-/

/-- A single alternative. -/
structure Alt (d : L.Desc) where
  W : Window b d.k
  subs : d.W.Subs W
  bit : W.V → Bool
  obs : observations W.terminal bit (Multiset.tab id) = L.obs d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap (v : W.V) (s : (rule v).state) : |(rule v).wt s| ≤ 1
  e : ℤ

namespace Alt

variable {d : L.Desc} (a : Alt d)

def size := Nat.card a.W.V

def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum

def value : (Fin d.k → Socket ℕ) → ℤ :=
  a.W.part a.rule

end Alt

structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → (E → ℤ)

namespace Catalog

variable {E : Type} (C : L.Catalog E)

abbrev J (d : L.Desc) := Fin (C.count d)

abbrev Tag := (d : L.Desc) × C.J d

abbrev win (t : C.Tag) : Window b t.1.k := (C.alt t.1 t.2).W

abbrev edge (t : C.Tag) := t.1.edge

abbrev R := Vert C.win

def bit (r : C.R) := (C.alt r.1.1 r.1.2).bit r.2

def terminal (r : C.R) := (C.win r.1).terminal r.2

abbrev sock := Zipper.sock C.win C.edge

/-- Input expansion of a multiset of tags. -/
def before (p : Multiset C.Tag) := flat (p.map Sigma.fst)

/-- Output expansion. -/
def after (p : Multiset C.Tag) := p.bind (Zipper.rows C.win)

/-- Repackaging map (inverse of `after` on balanced records). -/
abbrev pack := Zipper.pack C.win

theorem bal_after (p : Multiset C.Tag) :
    Bal C.sock (C.after p) ↔ Bal L.sock (C.before p) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [after, sock, Zipper.balanced, before, Multiset.map_tab, bal_flat]

theorem obs_after (p : Multiset C.Tag) :
    observations C.terminal C.bit (C.after p) = L.obs (C.before p) := by
  rw [after, observations_bind, before, flat, Knit.obs, observations_bind,
      Multiset.bind_map]
  congr 1
  funext t
  rw [Zipper.rows, observations_tab]
  exact (C.alt _ _).obs

theorem pack_after (p : Multiset C.Tag) : C.pack (C.after p) = p :=
  Zipper.pack_flat ..

theorem after_pack {m : Multiset C.R} (h : Bal C.sock m) :
    C.after (C.pack m) = m :=
  Zipper.flat_pack _ _ h

/-- Soundness after expansion, reduced to the case where the input
expansion is already known valid. -/
private theorem sound_valid {V : Type} [Finite V] {G : Map V} {g : V → C.R}
    (hm : G.Match (onPorts C.sock g))
    {I : Type} [Fintype I] (f : I → C.Tag)
    (he : C.after (Multiset.tab f) = Multiset.tab g)
    (hv : L.Valid x (C.before (Multiset.tab f))) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d (i : I) := (f i).1
  replace hv : L.Valid x (flat (Multiset.tab d)) := by
    rwa [before, Multiset.map_tab] at hv
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp hv.bal)
  let P : L.Exhibit ⟨_,hv⟩ := ⟨I,d,rfl,φ,hinv,hφ⟩

  have hf : Injective f := fun _ _ h => P.inj (congrArg Sigma.fst h)
  rw [after, ← Zipper.tab_present] at he
  refine Map.Match.transfer
    (Zipper.matches_glue C.win C.edge f hinv hφ) hm he
    (Zipper.injective_sock C.win C.edge f hf P.stubs_inj) ?_
  change (glue (Zipper.windows C.win f) φ hinv).Panel (terminals _)
  exact glue_subs (W := windows d) (fun i => (C.alt _ _).subs) P.panel

theorem sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match (onPorts C.sock g))
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  have hb := bal_tab.mpr ⟨_,hm⟩
  obtain ⟨p,hp⟩ : ∃ p, C.after p = Multiset.tab g := ⟨_,C.after_pack hb⟩
  have hb' := (C.bal_after p).mp (hp.symm ▸ hb)
  have hr' : L.roots (C.before p) ≤ 1 := by
    rw [Knit.roots_obs, ← C.obs_after p, hp, count_observations]
    exact hr
  have hn : C.before p ≠ 0 := by
    obtain ⟨v⟩ := hne
    have : g v ∈ C.after p := hp.symm ▸ Multiset.mem_tab.mpr ⟨_,rfl⟩
    obtain ⟨t,ht,_⟩ := Multiset.mem_bind.mp this
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
    have : a ∈ C.before p :=
      (Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,ht,rfl⟩,ha⟩)
    intro h
    rw [h] at this
    simp at this
  obtain ⟨x,hv,_⟩ := Knit.existsUnique_valid hb' hr' hn
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  exact C.sound_valid hm f hp hv

open Classical in
/-- The expanded deck. A record is a vertex of a tagged window. -/
def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key C.win L.K
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt r.1.1 r.1.2).heat r.2
  rule r := (C.alt r.1.1 r.1.2).rule r.2
  cheap r := (C.alt r.1.1 r.1.2).cheap r.2

theorem valid_after (p : Multiset C.Tag) :
    C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have he : C.output.obs (C.after p) = L.obs (C.before p) := C.obs_after p
  change C.output.toKnit.Valid x (C.after p) ↔ L.toDeck.toKnit.Valid x (C.before p)
  have hout := C.output.toKnit.valid_obs (x := x) (C.after p)
  have hin := L.toDeck.toKnit.valid_obs (x := x) (C.before p)
  refine hout.trans (Iff.trans ?_ hin.symm)
  exact and_congr (C.bal_after p) (he ▸ Iff.rfl)

/-- Send a new configuration to the old. -/
def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨C.before (C.pack u.rows), (C.valid_after _).mp ((C.after_pack u.valid.bal).symm ▸ u.valid)⟩

section

variable {c : L.Cfg x} (P : L.Exhibit c)

abbrev Choices := (i : P.I) → C.J (P.d i)

abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨P.d i,j i⟩

abbrev tags (j : C.Choices P) := Multiset.tab (C.tag P j)

theorem before_tags (j : C.Choices P) : C.before (C.tags P j) = c.rows := by
  rw [before, tags, Multiset.map_tab]
  exact P.rows

/-- Expand an exhibit with a tuple of choices. -/
def expand (j : C.Choices P) : C.output.Cfg x :=
  ⟨C.after (C.tags P j), by
    rw [C.valid_after, C.before_tags]
    exact c.valid⟩

theorem back_expand (j : C.Choices P) : C.back (C.expand P j) = c := by
  apply Knit.Cfg.ext
  change C.before (C.pack (C.after (C.tags P j))) = _
  rw [C.pack_after, C.before_tags]

private theorem lift_multiset {I X : Type} [Finite I] {Y : X → Type}
    {m : Multiset (Sigma Y)} {f : I → X}
    (h : m.map Sigma.fst = Multiset.tab f) :
    ∃ j : (i : I) → Y (f i), Multiset.tab (fun i => (⟨_,j i⟩ : Sigma Y)) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq h
  rw [← funext hg]
  exact ⟨fun i => (g i).2, rfl⟩

theorem surj (u : C.output.Cfg x) (h : C.back u = c) : ∃ j, C.expand P j = u := by
  have e : (C.pack u.rows).map Sigma.fst = Multiset.tab P.d :=
    P.tab_unique (congrArg Knit.Cfg.rows h)
  obtain ⟨j,hj⟩ := lift_multiset e
  exact ⟨j,Knit.Cfg.ext ((congrArg C.after hj).trans (C.after_pack u.valid.bal))⟩

theorem injective : Injective (C.expand P) := by
  intro j k h
  have he : C.tags P j = C.tags P k := by
    rw [← C.pack_after (C.tags P j), ← C.pack_after (C.tags P k)]
    exact congrArg (fun u => C.pack u.rows) h
  have ht : C.tag P j = C.tag P k :=
    Multiset.tab_ext P.inj (p := Sigma.fst) (fun _ => rfl) (fun _ => rfl) he
  exact funext fun i => eq_of_heq (Sigma.mk.inj (congrFun ht i)).2

/-- No overcount, no undercount. -/
def equiv : C.Choices P ≃ {u // C.back u = c} :=
  Equiv.ofBijective (fun j => ⟨C.expand P j,C.back_expand P j⟩) ⟨
    fun _ _ h => C.injective P (congrArg Subtype.val h),
    fun u => (C.surj P u.1 u.2).imp fun _ h => Subtype.ext h⟩

theorem equiv_apply (j : C.Choices P) : (C.equiv P j).1 = C.expand P j := rfl

end

/-! ### Accounting identities -/

theorem charge_cases (t : C.Tag) (v : (C.win t).V) :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by
  dsimp only [output]
  split
  · exact .inl rfl
  · exact .inr rfl

theorem cost_tag (t : C.Tag) :
    C.output.cost (Zipper.rows C.win t) = C.charge t.1 t.2 := by
  let := Fintype.ofFinite (C.win t).V
  erw [Knit.cost, Zipper.rows, Multiset.map_tab, Multiset.sum_tab]
  dsimp only [output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  · rw [ite_eq_left rfl]
  · exact fun _ h => ite_eq_right h


variable {c : L.Cfg x} (P : L.Exhibit c)

theorem size (j : C.Choices P) :
    (C.expand P j).rows.card = ∑ i, (C.alt (P.d i) (j i)).size := by
  change (C.after _).card = _
  rw [after, tags, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply, Zipper.rows, Multiset.card_tab]
  rfl

theorem mass (q : ℕ) (j : C.Choices P) :
    C.output.mass q (C.expand P j).rows = ∑ i, (C.alt (P.d i) (j i)).mass q := by
  change C.output.mass q (C.after _) = _
  erw [after, tags, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Knit.mass, Zipper.rows, Multiset.map_tab]
  rfl

theorem cost (j : C.Choices P) :
    C.output.cost (C.expand P j).rows = ∑ i, C.charge (P.d i) (j i) := by
  change C.output.cost (C.after _) = _
  erw [after, tags, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => C.cost_tag _

theorem weight {l : ℕ} (hs : ∀ d j v, ((C.alt d j).rule v).Small l)
    (j : C.Choices P) :
    C.output.weight (C.expand P j) =
      ∑ y : P.Data l, ∏ i, (C.alt (P.d i) (j i)).value (y.get i) :=
  deck_factor (Zipper.windows C.win (C.tag P j)) C.output P.inv _
    (Zipper.tab_present ..)
    (Zipper.matches_glue C.win C.edge (C.tag P j) P.inv P.fits)
    (fun v => hs (P.d v.1) (j v.1) v.2)

end Catalog
end CutDeck

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
