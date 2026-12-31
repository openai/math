module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Focus
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Word-level syntax along Kit and Face enlargement and grade reprints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Filter

variable {I J : Type}

structure Follow (s : Station I) (t : Station J) (g : J → I) : Prop where
  tendsto : Tendsto g t.U.f s.U.f
  kits : ∀ᶠ j in t.U.f, s.K (g j) ≤ t.K j
  face : s.F ⊆ t.F
  slots : s.F.slots = t.F.slots
  batch : t.batch ≤ s.batch
  pad : s.pad = t.pad

def Reprint (V : UFrame J) (g : J → I) {M : Machine I} {N : Machine J}
    (a : Batch M.N) (b : Batch N.N) : Prop :=
  ∀ᶠ j in V.f, grades (b j) ⊆ grades (a (g j))

namespace Follow
variable {s : Station I} {t : Station J} {g : J → I} {w : Qty} {y : I → Qty}
variable (h : Follow s t g)
include h

theorem white (p : s.F.White w) : t.F.White w :=
  ⟨p.supports.mono h.face,p.nonneg,h.slots ▸ p.positive⟩

theorem onSlots (S) : Follow (s.onSlots S) (t.onSlots S) g :=
  ⟨h.tendsto, h.kits, Finset.filter_subset_filter _ h.face,
    show (s.F.onSlots S).slots = (t.F.onSlots S).slots by
      rw [Face.slots_onSlots,Face.slots_onSlots,h.slots],
    h.batch,h.pad⟩

theorem gate {d} (p : s.Gate d) : t.Gate d := by
  intro ht
  have ne : s.F.slots.Nonempty := h.slots.symm ▸ Face.slots_nonempty ht
  exact h.batch.trans (p (Finset.image_nonempty.mp ne))

theorem near (p : Near s y w) : Near t (fun j => y (g j)) w where
  supports := p.supports.mono h.face
  current := h.tendsto.eventually (p.current.mono fun _ f => f.mono h.face)
  le := h.tendsto.eventually p.le
  upper c ε e := h.pad ▸ h.tendsto.eventually (p.upper c ε e)

theorem approaches (p : Approaches s.U s.F y w) :
    Approaches t.U t.F (fun j => y (g j)) w := by
  have q := p.enlarge h.face
  exact ⟨q.supports,h.tendsto.eventually q.current,h.tendsto.eventually q.le,q.tendsto.comp h.tendsto⟩

theorem forMark {d : Marker} (p : d.For s.F) : d.For t.F :=
  ⟨p.1.trans h.slots,p.2.1,p.2.2.enlarge h.face⟩

variable {A : I → Tokens}

theorem spare (p : RoleSpare s.U A) : RoleSpare t.U (fun j => A (g j)) := by
  obtain ⟨f,u,v⟩ := p
  exact ⟨f,u,h.tendsto.eventually v⟩

theorem allowed (p : Allowed s.U s.K s.F A) : Allowed t.U t.K t.F (fun j => A (g j)) :=
  .enlarge ⟨h.tendsto.eventually p.valid,h.tendsto.eventually p.fits⟩ h.kits h.face

theorem focal {a : Stereo.Sticker I} (trim : t.trim = RoleSpare t.U)
    (p : a.Focal s) : (a.reindex g).Focal t where
  white := h.white p.white
  width := h.near p.width
  allowed := h.allowed p.allowed
  marked := by
    filter_upwards [h.tendsto.eventually p.marked,h.tendsto.eventually p.allowed.valid,h.kits]
      with j m v k
    exact ⟨(Kit.marked_iff k v).mp m.1,m.2.trans h.slots⟩
  gate := h.tendsto.eventually (p.gate.mono fun _ e => h.gate e)
  trim := trim.symm ▸ h.spare p.roleSpare
  plain := h.tendsto.eventually p.plain
  forMark := h.tendsto.eventually (p.forMark.mono fun _ e => h.forMark e)
  strip := h.tendsto.eventually p.strip
  roleSpare := h.spare p.roleSpare
  same := (h.tendsto.eventually p.same).mono fun _ m t ht =>
    (m t ht).imp id fun v => ⟨v.1,h.batch.trans v.2⟩

end Follow

variable {s : Station I} {t : Station J} {g : J → I}
variable {M : Machine I} {N : Machine J}
variable {a : Batch M.N} {b : Batch N.N}

theorem Reprint.term {V} (e : Reprint V g a b) :
    ∀ᶠ j in V.f, ∀ k, ∃ l,
      ((b j).term k).g = ((a (g j)).term l).g ∧
        word ((b j).term k) = word ((a (g j)).term l) := by
  filter_upwards [e] with j r k
  obtain ⟨l,d⟩ := r (a := ((b j).term k).g) ⟨k,rfl⟩
  exact ⟨l,d.symm,congrArg undeg d.symm⟩

theorem Reprint.use {V} (e : Reprint V g a b) :
    ∀ᶠ j in V.f, b.use j ⊆ a.use (g j) := by
  filter_upwards [e.term] with j v
  apply b.use_subset j
  intro k
  obtain ⟨l,_,d⟩ := v k
  rw [d]
  exact a.subset_use _ _

namespace Follow

variable (h : Follow s t g) {w : Qty} (r : Reprint t.U g a b)
include h r

private theorem terms {y : I → Qty}
    (p : ∀ᶠ i in s.U.f, ∀ k, let x := (a i).term k
      deg (word x) = x.g ∧ (word x).width = y i) :
    ∀ᶠ j in t.U.f, ∀ k, let x := (b j).term k
      deg (word x) = x.g ∧ (word x).width = y (g j) := by
  filter_upwards [h.tendsto.eventually p,r.term] with j v e k
  obtain ⟨l,u,d⟩ := e k
  dsimp
  rw [u,d]
  exact v l

theorem shoal (p : Shoal s w a) : Shoal t w b := by
  obtain ⟨⟨y,q,v⟩,al,sp⟩ := p
  exact ⟨⟨_,h.near q,h.terms r v⟩,(h.allowed al).mono r.use,(h.spare sp).mono r.use⟩

theorem shard (al : Allowed s.U s.K s.F a.use) {S} (p : Shard s S a) :
    Shard t S b := by
  filter_upwards [h.tendsto.eventually p,h.tendsto.eventually al.valid,h.kits,r.term]
    with j v u kit e k
  obtain ⟨l,_,d⟩ := e k
  rw [d]
  obtain ⟨m,km,sl,gate⟩ := v l
  exact ⟨m,(Kit.marked_iff kit ((Finset.filter_subset ..).trans
    ((a.subset_use _ l).trans u))).mp km,
    sl.trans (h.onSlots _).slots,(h.onSlots _).gate gate⟩

theorem tandem {S T} {p : Lamps M} {q : Lamps N} (e : Tandem s p S T w a)
    (room : HasRoom t.U q b) : Tandem t q S T w b :=
  ⟨h.shoal r e.toShoal,h.white e.white,
    h.shard r e.allowed e.left,h.shard r e.allowed e.right,room⟩

theorem swarm {q : Lamps N} {vol} (cal : Calories t q vol) (p : Swarm s w a)
    (room : HasRoom t.U q b) : Swarm t w b := by
  obtain ⟨_,p'⟩ := p.markers
  have m : ∀ᶠ j in t.U.f, ∃ d : (b j).idx → Marker, ∀ k,
      (t.K j).Marked (word ((b j).term k)) (d k) ∧ (d k).slots = t.F.slots ∧ t.Gate (d k) := by
    filter_upwards [h.tendsto.eventually p',h.tendsto.eventually p.allowed.valid,h.kits,r.term]
      with j v u kit e
    obtain ⟨m,f,_⟩ := v
    choose l _ d using e
    refine ⟨fun k => m (l k),fun k => ?_⟩
    rw [d k]
    exact ⟨(Kit.marked_iff kit ((a.subset_use _ _).trans u)).mp (f _).1,
      (f _).2.1.trans h.slots,h.gate (f _).2.2⟩
  obtain ⟨d,g⟩ := t.U.eventually_exists.mp m
  exact (cal.of_hasRoom (h.shoal r p.toShoal) (h.white p.white)
    (show Stamping.Valid t d from g) room).swarm

variable {y : I → Qty} {d : I → Marker}

theorem clear (p : Clear (D := Unit) s ⟨a,w,y,()⟩) :
    Clear (D := Unit) t ⟨b,w,fun j => y (g j),()⟩ :=
  ⟨h.approaches p.approaches,(h.allowed p.allowed).mono r.use,h.terms r p.term⟩

theorem regular (p : s.Open a.use) : t.Open b.use :=
  ⟨(h.spare p.spare).mono r.use,
    ((h.tendsto.eventually p.regular).and r.use).mono fun _ e => e.1.mono e.2⟩

theorem badge (al : Allowed s.U s.K s.F a.use) (p : PIT.Badge s a d) :
    PIT.Badge t b (fun j => d (g j)) := by
  filter_upwards [h.tendsto.eventually p,h.tendsto.eventually al.valid,h.kits,r.term]
    with j v u kit e
  refine ⟨fun k => ?_, h.forMark v.2.1,h.gate v.2.2⟩
  obtain ⟨l,_,d⟩ := e k
  rw [d]
  exact (Kit.marked_iff kit ((a.subset_use _ l).trans u)).mp (v.1 _)

end Follow

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
