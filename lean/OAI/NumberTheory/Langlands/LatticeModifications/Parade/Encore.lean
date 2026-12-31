module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Synced.Samples
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Grandstand
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Moving in Finale, moving on samples

For Passes and for palette growth on one Snap with uniform admission.
Use `Synced.takes` to actually follow an object sample-by-sample.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open CategoryTheory.Langlands
open _root_.Filter
open Wall Emission
open _root_.CategoryTheory DG
open Supply Lander Author Album Snap _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U} {border : Legend.Patch l}
  {a a' : b.Snap} {f g : Face} {r : ℝ} {c : Seal.Mode}
  {J : Type} {V : UFrame J} {s₀ : Spool x U V}
  [Serre.Available.{0}]

variable (s₀) in
abbrev entries (c : Seal.Mode) (f : Face) (a : b.Snap) (g : Face) (a' : b.Snap)
    (i : J) : (s₀.pass f a c i).C ⟶ (s₀.pass g a' c i).C :=
  (s₀.frame i).run.years.next U c f a.m g a'.m

variable (s₀) in
abbrev Syncs (c : Seal.Mode) (f : Face) (a : b.Snap) (g : Face) (a' : b.Snap) :=
  Synced (s₀.pass f a c) (s₀.pass g a' c) (s₀.scan f a c) (s₀.scan g a' c)

omit [Serre.Available] in
theorem lane_reshoot (l : a.Lane f) (b' : Album x U) :
    (a.reshoot b').Lane f :=
  let ⟨_,v,i⟩ := l.focus
  ⟨⟨_, ⟨v.fits, v.under, v.ok, v.back⟩, i⟩, l.covers, l.nonempty⟩

omit [Serre.Available] in
theorem pass_reshoot (h : Pass f a a' r) (b' : Album x U) :
    Pass f (a.reshoot b') (a'.reshoot b') r :=
  ⟨lane_reshoot h.source b', lane_reshoot h.target b', h.deck,h.cofinal,h.rate⟩

variable [LocalCore C] [SemTensor C] [TailTensor C] (t : s₀.Turning border)
include t

omit [Serre.Available] in
private theorem lane_choir (l : a.Lane f) :
    s₀.years.Choir s₀.split s₀.buttons s₀.grade f (s₀.records a) :=
  let ⟨_,v,_⟩ := l.focus
  t.choir v l.covers l.nonempty

variable [AlbumLaw]

private theorem lane_stock (l : a.Lane f) (c : Seal.Mode) :
    (Catalog.family V (s₀.pass f a c)).Stock (f.light s₀.grade) :=
  (AlbumLaw.archive c (lane_choir t l)).inStock

theorem lane_take [BookLaw] (l : a.Lane f) (X : (s₀.finale f a c).C.Obj) :
    ∃ y, Spool.Take X y :=
  (lane_stock t l c).inPrint.valid.exists_rep _

variable [BookLaw] [SealLaw] [Price.InitialAPI] [DayLaw]

omit [AlbumLaw] [Price.InitialAPI] in
private theorem passports (l : a.Lane f) (m : a'.Lane g)
    (k : Theme.Records.Augment U f a.m g a'.m r)
    (e : ∀ᶠ j in V.f, (s₀.pass g a' c j).P.Admits f.cone (f.route g)) :
    ∀ᶠ j in V.f, (s₀.pass f a c j).Passport (s₀.pass g a' c j) (f.route g)
      r (entries s₀ c f a g a' j) :=
  (t.frames.and e).mono fun _ ⟨en,e⟩ =>
    (Theme.Show.Admission.points
      ⟨year_sale en (lane_reshoot l _) (lane_reshoot m _) k c,e⟩).toPassport

omit [AlbumLaw] [Price.InitialAPI] in
private theorem passes (l : a.Lane f) (m : a'.Lane f)
    (k : Theme.Records.Augment U f a.m f a'.m r) (c : Seal.Mode) :
    ∀ᶠ j in V.f, (s₀.pass f a c j).Passport (s₀.pass f a' c j) (.id f)
      r (entries s₀ c f a f a' j) := by
  rw [← Face.route_self]
  refine passports t l m k (.of_forall fun j => ?_)
  exact ((s₀.frame j).run.years.stage U).admits_here _ _ _

variable (law : RecordLaw K c)
include law

theorem sync_face (l : a.Lane f) (m : a'.Lane f)
    (k : Theme.Records.Augment U f a.m f a'.m r) :
    Syncs s₀ c f a f a' (s₀.enter f a f a' c) (entries s₀ c f a f a') where
  cheap := (Window.id ..).cheap (lane_stock t l c) (lane_stock t m c)
    tendsto_const_nhds (passes t l m k c)
  comm :=
    let x := lane_choir t l
    let y := lane_choir t m
    (law.scanRules (π := s₀.split)).incl t.outer x.bij
      (r := fun _ => r) ⟨r,k.pos,tendsto_const_nhds⟩
      ⟨x.full,y.full,s₀.play_aug k⟩
      ((x.rows.and y.rows).mono fun _ ⟨u,v⟩ => ⟨u,v,k⟩)

theorem sync_back (k : Pass f a a' r)
    [IsIso (s₀.enter f a f a' c)] [∀ j, IsIso (entries s₀ c f a f a' j)] :
    Syncs s₀ c f a' f a (inv (s₀.enter f a f a' c))
      (fun j => inv (entries s₀ c f a f a' j)) :=
  (sync_face t law k.source k.target k.rate).back
    ((Window.id ..).cheap_inv (lane_stock t k.source c) (lane_stock t k.target c)
      tendsto_const_nhds k.rate.pos (passes t k.source k.target k.rate c)
      (.of_forall fun _ => ⟨inferInstance,rfl⟩))
    (.of_forall fun _ => IsIso.hom_inv_id _)

theorem sync_grow (l : a.Lane f) (m : a.Lane g)
    (i : f ⊆ g) (e : f.slots = g.slots)
    (finale : (s₀.finale g a c).P.Admits f.cone (f.route g))
    (rows : ∀ᶠ j in V.f, (s₀.pass g a c j).P.Admits f.cone (f.route g))
    (w : Window V (s₀.pass g a c) f.cone (f.route g)) :
    Syncs s₀ c f a g a (s₀.enter f a g a c) (entries s₀ c f a g a) where
  cheap := w.cheap (lane_stock t l c) (lane_stock t m c)
    tendsto_const_nhds (passports t l m (.self _ i e) rows)
  comm :=
    let x := lane_choir t l
    let y := lane_choir t m
    (law.scanRules (π := s₀.split)).enter t.outer x.bij w
      ⟨i,e,x.full,y.full,finale⟩
      (((x.rows.and y.rows).and rows).mono fun _ ⟨⟨u,v⟩,z⟩ => ⟨i,e,u,v,z⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
