module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Outfit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Nest
import OAI.NumberTheory.Langlands.Length.EGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.CatExact

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Rewrapping an inserted batch to the right
-/

@[expose] public section

open PIT

namespace Wrap

variable {I : Type} {M : Machine I} {U : UFrame I}
    {a b c d x y z w : PIT.Batch M.N}

def Square (A : Wrap (M := M) U a x) (B : Wrap (M := M) U b y)
    (f : MX M a b) (g : MX M x y) :=
  (A.there.seq g).Same U (f.seq B.there)

namespace Square

variable {A : Wrap (M := M) U a x} {B : Wrap (M := M) U b y}
    {f : MX M a b} {g : MX M x y} (h : A.Square B f g)
include h

lemma trans {X : Wrap (M := M) U x c} {Y : Wrap (M := M) U y d}
    {t : MX M c d} (s : X.Square Y g t) :
    (A.trans X).Square (B.trans Y) f t := by
  change MX.Same U ((A.there.seq _).seq t) (f.seq (B.there.seq _))
  rw [MX.assoc]
  refine ((MX.Same.refl _).seq s).trans ?_
  rw [← MX.assoc, ← MX.assoc]
  exact MX.Same.seq h (.refl _)

lemma symm : A.symm.Square B.symm g f := by
  change (A.back.seq f).Same U (g.seq B.back)
  have s := MX.Same.seq h (MX.Same.refl (U := U) B.back)
  rw [MX.assoc, MX.assoc] at s
  have t := s.trans ((MX.Same.refl _).seq B.cancel)
  rw [MX.seq_id] at t
  exact ((MX.Same.refl A.back).seq t.symm).trans (A.symm.cancel_seq _)

lemma left (c) : (A.wl c).Square (B.wl c) (f.wl c) (g.wl c) := by
  have t := MX.Same.wl h c
  rw [MX.wl_seq, MX.wl_seq] at t
  exact t

lemma right (c) : (A.wr c).Square (B.wr c) (f.wr c) (g.wr c) := by
  have t := MX.Same.wr h c
  rw [MX.wr_seq, MX.wr_seq] at t
  exact t

end Square

lemma cast_square (A : Wrap (M := M) U a x) (B : Wrap (M := M) U b y)
    (g : MX M x y) :
    A.Square B (A.cast B g) g := by
  unfold Square cast
  rw [MX.assoc, MX.assoc]
  have s := (MX.Same.refl g).seq B.cancel'
  rw [MX.seq_id] at s
  exact (MX.Same.refl _).seq s.symm

lemma of_rib {f : MX M a b} {g : MX M x y} {p : Rib a x} {q : Rib b y}
    (h : p.hom.seq g = f.seq q.hom) :
    (rib (U := U) p).Square (rib q) f g := by
  change MX.Same U (p.hom.seq g) (f.seq q.hom)
  rw [h]

def hem (x a b : PIT.Batch M.N) :
    Wrap (M := M) U ((x.mul a).mul b) ((x.mul b).mul a) :=
  ((rib (.assoc _ _ _)).trans ((rib (.braid _ _)).wl x)).trans (rib (.assoc _ _ _)).symm

lemma hem_square (x b) (f : MX M a c) :
    (hem (U := U) x a b).Square (hem x c b) ((f.wl x).wr b) (f.wl (x.mul b)) :=
  ((of_rib (Rib.assoc_mid ..)).trans ((of_rib (Rib.braid_left ..)).left _)).trans
    (of_rib (Rib.assoc_right ..)).symm

/-- plate (s, a, y) rewrapped via a belt from a to (x,c). -/
def dress (s y : PIT.Batch M.N) (A : Wrap (M := M) U a (x.mul c)) :
    Wrap (M := M) U ((s.mul a).mul y) ((s.mul (x.mul y)).mul c) :=
  (((((A.wl s).wr y).trans (rib (.assoc _ _ _))).trans ((hem x c y).wl s)).trans
    (rib (.assoc _ _ _)).symm)

lemma dress_square (s y : PIT.Batch M.N)
    (A : Wrap (M := M) U a (x.mul c)) (B : Wrap (M := M) U b (x.mul d))
    (f : MX M c d) :
    (A.dress s y).Square (B.dress s y)
      (((A.cast B (f.wl x)).wl s).wr y)
      (f.wl (s.mul (x.mul y))) :=
  (((((A.cast_square B _).left _).right _).trans
    (of_rib (Rib.assoc_mid ..))).trans
      ((hem_square x y f).left _)).trans (of_rib (Rib.assoc_right ..)).symm

end Wrap

end

/-!
## Cancellations for card isomorphisms
-/

@[expose] public section

open PIT Filter _root_.CategoryTheory
open scoped Ac

namespace Wrap

variable {I : Type} [Serre.Available.{0}] {M : Machine I} {U : UFrame I}
    {a b p q : PIT.Batch M.N} {v : Viewer M}

omit [Serre.Available] in
theorem ok (A : Wrap U a p) (h : CardOK U v a) : CardOK U v p := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [h,A.cancel'] with i u hi
  have id : v.map A.back i ≫ₐ v.map A.there i = aid _ := by
    rw [← v.map_seq, ← v.map_id]
    unfold Viewer.map MX.glow MX.fire
    rw [hi]
  have mono : (v.map A.back i).Monic := by
    apply Mor.Monic.of_seq (g := v.map A.there i)
    rw [id]
    exact (Mor.IsIso.aid _).monic
  exact ((len _).monic_le mono).trans u

def iso (A : Wrap U a p) (h : CardOK U v a) : card U v a ≅ card U v p where
  hom := postmark U v A.there
  inv := postmark U v A.back
  hom_inv_id :=
    (postmark_seq h (A.ok h) h _ _).symm.trans ((postmark_same A.cancel).trans (postmark_id h))
  inv_hom_id :=
    (postmark_seq (A.ok h) h (A.ok h) _ _).symm.trans
      ((postmark_same A.cancel').trans (postmark_id (A.ok h)))

lemma Square.comm {A : Wrap U a p} {B : Wrap U b q} {f g}
    (s : A.Square B f g) (h : CardOK U v a) (k : CardOK U v b) :
    postmark U v f ≫ₐ (B.iso k).hom = (A.iso h).hom ≫ₐ postmark U v g :=
  (postmark_seq h k (B.ok k) _ _).symm.trans
    ((postmark_same s).symm.trans (postmark_seq h (A.ok h) (B.ok k) _ _))

end Wrap

end

/-!
## Repack in a nest
-/

@[expose] public section

open _root_.CategoryTheory DG PIT Emission Supply Filter

namespace Nest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
variable [Serre.Available.{0}] (n : Nest K T L)

variable {s : Lot n.H}

/-- Stamping context after the ruler has loaded the input. -/
def drum (a : s.yard n.v) (u : L) : Context n.M Idle where
  stamp := n.stamp
  pre := a.grain.sheet 0 * n.ruler.sheet u

abbrev bundle (a : s.yard n.v) (u : L) (b : PIT.Batch n.M.N) :=
  (n.drum a u).sheet.box.mul b

abbrev box (a : s.yard n.v) (u : L) (b : PIT.Batch n.M.N) :
    n.bill.reader.heart.C :=
  card n.U n.v (n.bundle a u b)

abbrev slip (a : s.yard n.v) (u : L) {b c : PIT.Batch n.M.N} (f : MX n.M b c) :
    n.box a u b ⟶ n.box a u c :=
  postmark n.U n.v (f.wl _)

/-- Wrapper: dressed plate vs dress the plate (insert batch to the right). -/
def adjust (o : Outfit s n.v) (a : s.yard n.v) (u : L) :
    Wrap n.U (n.tile (o.obj a) u) (n.bundle a u o.batch) :=
  (o.belt a).dress _ _

abbrev Dry (o : Outfit s n.v) (a : s.yard n.v) (u : L) :=
  CardOK n.U n.v (n.tile (o.obj a) u)

variable {n} {o d : Outfit s n.v} {a : s.yard n.v} {u : L}

namespace Dry

lemma ok (h : n.Dry o a u) : CardOK n.U n.v (n.bundle a u o.batch) :=
  (n.adjust o a u).ok h

def iso (h : n.Dry o a u) :
    n.roll.obj (n.node (o.obj a)) u ≅ n.box a u o.batch :=
  (n.adjust o a u).iso h

lemma comm (h : n.Dry o a u) (k : n.Dry d a u) (f : MX n.M o.batch d.batch) :
    n.letter (o.obj a) (d.obj a) (o.stripe d f a) u ≫ k.iso.hom =
      h.iso.hom ≫ n.slip a u f :=
  (Wrap.dress_square n.stamp.batch (n.batch u) (o.belt a) (d.belt a) f).comm h k

end Dry

namespace Valid

variable (h : n.Valid)
include h

lemma dry (o : Outfit s n.v) (a) : ∀ᶠ u in n.high, n.Dry o a u :=
  h.tileOK _

omit h [Serre.Available] in
private lemma push {C : Type} [SmallCategory C] {a b c d : C} {f : a ⟶ b} {g : c ⟶ d}
    {e : a ≅ c} {e' : b ≅ d} (eq : f ≫ e'.hom = e.hom ≫ g) (hg : IsIso g) :
    IsIso f := by
  have : IsIso (f ≫ e'.hom) := by rw [eq]; infer_instance
  exact IsIso.of_isIso_comp_right f e'.hom

variable [MoritaLaw] {p : Parking.Spot n.U n.H.region}

lemma board {f} (z : (Outfit.base s n.v).Tagged p d f)
    (iso : ∀ a : s.yard n.v, ∀ᶠ u in n.high, IsIso (n.slip a u f)) :
    Reboard n.j (s.visit n.v p) (d.lift h.hinge p) := by
  refine ⟨z.kickoff h.hinge, fun a =>
    h.address.iso h.hinge h.shows.toDetects h.read (z.posts a) ?_⟩
  filter_upwards [iso a, h.dry (Outfit.base s n.v) a, h.dry d a] with u i b c
  exact push (b.comm c f) i

end Valid

namespace Valid

variable (h : n.Valid)
include h

omit h in
lemma first (a : s.yard n.v) : Parcel n.M n.st n.H.roles (a.grain.sheet (0 : Idle)) :=
  (s.grown a.grown).parcel _

lemma second (u : L) : Parcel n.M n.st n.e.roles (n.ruler.sheet u) :=
  n.e.packet_parcel (h.packet u)

lemma rightDisjoint (u : L) {A}
    (w : Usage n.U n.st.K n.st.F n.H.roles A) :
    ∀ᶠ i in n.U.f, Disjoint (A i) ((n.batch u).use i) := by
  filter_upwards [h.setup.roles, w.roles, (h.second u).usage.roles] with i d a b
  exact Finset.disjoint_left.mpr fun t x y => Set.disjoint_left.mp d (a t x) (b t y)

lemma drumOK (a : s.yard n.v) (u : L) : (n.drum a u).OK n.st := by
  have p := first a
  have r := p.free.mul (h.second u).free (h.rightDisjoint u p.usage)
  exact ⟨h.setup.stamp.1, r, h.setup.stamp.2 _ r.allowed r.usage.spare⟩

lemma drumUse (a : s.yard n.v) (u : L) {A}
    (w : Usage n.U n.st.K n.st.F n.H.roles A)
    (fresh : ∀ᶠ i in n.U.f, Disjoint (a.grain.w i) (A i)) :
    (n.drum a u).Use n.st A := by
  refine ⟨?_, h.setup.stamp.2 _ w.toAllowed w.spare⟩
  rw [← Grain.box_use] at fresh
  filter_upwards [fresh, h.rightDisjoint u w, (first a).clean.use_mul (h.second u).clean]
    with i x y sub
  exact (Finset.disjoint_union_left.mpr ⟨x,y.symm⟩).mono_left sub

lemma drumLive (a : s.yard n.v) :
    ∀ᶠ u in n.high, n.e.head.Live (n.drum a u).sheet.tag := by
  filter_upwards [h.live (n.node ((s.into n.v).obj a))] with u hu
  change n.e.head.Live
    (0 + ((a.grain.sheet (0 : Idle)).tag + (n.ruler.sheet u).tag))
  rw [← add_assoc]
  exact hu

end Valid

end Nest

end

/-!
## Filler neutrality gives card isomorphisms
-/

@[expose] public section

open PIT Filter
open scoped Ac Topology

namespace FareNeutral

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]

lemma total {C : I → Ac.{0}} [∀ i, Abel (C i)] (P : ULPlan U C)
    {X Y : ∀ i, C i} (f : ∀ i, Mor (X i) (Y i)) (x : P.ok X) (y : P.ok Y)
    (ker : Tendsto (fun i => P.weight i (f i).ker.obj) U.f (𝓝 0))
    (quo : Tendsto (fun i => P.weight i (f i).range.quot) U.f (𝓝 0)) :
    (P.totalMap X Y f).IsIso := by
  rw [ULPlan.totalMap, dite_eq_left ⟨x,y⟩]
  refine (IsoA.hom_isIso _).seq (Mor.IsIso.seq ?_ (IsoA.inv_isIso _))
  rw [Mor.isIso_iff, Mor.monic_iff_ker, Mor.epic_iff_range,
    ← P.sub_ker, ← P.sub_range, ← le_bot_iff, ← top_le_iff,
    ← P.sub_bot (P.obj X x), ← P.sub_top (P.obj Y y), P.sub_le_iff, P.sub_le_iff]
  simp only [Length.eGap_bot, Length.eGap_top_left]
  exact ⟨ker,quo⟩

omit [Serre.Available] in
lemma cost {B : Bench} {p : Lamp B} (b : p.Balanced) (X : p.C) :
    p.ν X = len p.C X := by
  rw [Lamp.ν, b.factor, one_mul, Lamp.deep, b.dark]
  simp
  simpa using (len p.C).sb_add_quot (⊥ : Sb X)

variable {M : Machine I} {s : Station I} (v : Viewer M)

def tag {a b} (f : Tape M a b) : MX M a b := fun i _ => f.val i

lemma neutral (b : ∀ i, (v.lamp i).Balanced) {x y} (f : Tape M x y)
    (h : CardOK s.U v x) (k : CardOK s.U v y)
    (t : f.Neutral s v.lamp) :
    (postmark s.U v (tag f)).IsIso := by
  have step {Z} (z : Thin s v.lamp Z) :
      Tendsto (fun i => ENNReal.ofReal (len _ (Z i))) s.U.f (𝓝 0) := by
    unfold Thin at z
    simp only [cost (b _)] at z
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp z
  exact total _ _ h k (step t.1) (step t.2)

end FareNeutral

end

/-!
## Cash rule
-/

@[expose] public section

open _root_.CategoryTheory PIT Filter Supply

lemma safeCash {I D : Type} [AddCommGroup D] {M : Machine I}
    {s : Station I} {b : PIT.Batch M.N} {c : Context M D}
    (ok : c.OK s) (u : c.Use s b.use)
    (w : s.F.White c.sheet.tag.width) :
    Filler.Context s b c.sheet.box := by
  have m := ok.marked
  obtain ⟨R,bound⟩ := bounded_col m.approaches.current m.approaches.tendsto
  obtain ⟨k,t⟩ := m.mass
  refine ⟨max (R : ℝ) k, c.stamp.mark, ?_⟩
  filter_upwards [m.term,m.badge,m.allowed.valid,m.allowed.fits,t,bound,
    m.approaches.current,m.approaches.le,ok.fresh u,u.2] with i deg mark valid fits wt lim cur le fr bef
  refine ⟨?_,bef, le_trans wt (le_max_right _ _)⟩
  intro j
  have sub := c.sheet.box.subset_use i j
  refine ⟨_, (deg j).1.symm, {
    valid := sub.trans valid
    fits := fits.mono sub
    supp := (deg j).2.symm ▸ cur
    nonneg := (deg j).2.symm ▸ w.nonneg.trans le
    bound := fun a => ?_
    marked := mark.1 _
    slots := mark.2.1.1
  }, fr.mono_left sub⟩
  apply le_trans _ (le_max_left _ _)
  have t : (word ((c.sheet.box i).term j)).width a ≤ R :=
    (deg j).2.symm ▸ (le_abs_self _).trans (lim a)
  unfold Tokens.widthR
  exact_mod_cast t

open _root_.CategoryTheory DG PIT Emission Supply Filter

namespace Nest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
variable [Serre.Available.{0}] (n : Nest K T L)

variable {n} {s : Lot n.H}

lemma Valid.cash [Filler.Law] [MoritaLaw] (h : n.Valid)
    (ab : Aboard n.st n.v.lamp) (bal : ∀ i, (n.v.lamp i).Balanced)
    (p : Parking.Spot n.U n.H.region) (d : Outfit s n.v)
    (light : Filler.Feathery n.st d.batch)
    (load : Usage n.U n.st.K n.st.F n.H.roles d.batch.use)
    (fresh : ∀ a ∈ s.goods, ∀ᶠ i in n.U.f, Disjoint (a.w i) (d.batch.use i))
    (way : ∀ a, ((Outfit.base s n.v).obj a).Forward (d.obj a)) :
    Reboard n.j (s.visit n.v p) (d.lift h.hinge p) := by
  obtain ⟨f,full,uses⟩ := Filler.Law.cash ab bal light p.bank
  have z : (Outfit.base s n.v).Tagged p d (FareNeutral.tag f) :=
    ⟨by filter_upwards [uses] with i u _ using u, way⟩
  apply h.board z
  intro a
  filter_upwards [h.dry (Outfit.base s n.v) a, h.dry d a, h.drumLive a]
    with u a₀ a₁ live
  have sf := safeCash (h.drumOK a u)
    (h.drumUse a u load (fresh _ a.grown)) (h.basic.heading.bright live).1
  exact (Ac.isIso_iff _).mpr (FareNeutral.neutral _ bal _ a₀.ok a₁.ok (full _ sf))

end Nest

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
