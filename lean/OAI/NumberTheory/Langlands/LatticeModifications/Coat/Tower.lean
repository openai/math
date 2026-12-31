module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fibre
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve
public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk
public import OAI.NumberTheory.Langlands.ULPlan.Fun

/-!
# Books of slot films

The single-year data used to compare slots. We have a family
of films for all allowable slots. Maps between ambient
specializations, called lines here, yield threads; so do
crossings via prolongation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open scoped Ac

abbrev Scale (C : Ac) := AT (AF.id C) (AF.id C)

theorem scale_square {C : Ac} [Abel C] (t : Scale C) {X Y} (q : Sq X Y) :
    q.Square q (t.app X) (t.app Y) := by
  have h := (AF.Exact.id C).square_app (AF.Exact.id C) t q
  rwa [AF.Exact.id_sq] at h

theorem scale_narrow {C : Ac} [Abel C] (t : Scale C) {X Y} (q : Sq X Y)
    (h : t.app Y = 0) :
    (t.app X).push q.hi ≤ q.lo := by
  rw [Sq.hi, Sq.lo, ← (scale_square t q).push_le_iff, h]
  simp

variable {b : Bench} {H D : Heart} {e : b.Eye H} {d : Medium b.A}

structure Book (e : b.Eye H) (d : Medium b.A) (t : Scale H.C) (D : Heart) where
  Slot : Type
  film : Slot → Film e d D
  cut : Slot → Scale D.C
  follows (j X) :
    let w := (film j).wash X
    w.Follows w (t.app _) ((cut j).app _)

namespace Book
variable {t : Scale H.C} (p : Book e d t D)

@[instance_reducible]
def glass : Glass H.C D.C b.N p.Slot where
  v := e.eval
  atV j := (p.film j).v
  w j := (p.film j).wash
  Dye f := ∃ a, d.ok a ∧ ∀ j, f j = (p.film j).sp a

theorem dye_id (X) : p.glass.Dye (fun j => aid (p.glass.atV j X)) :=
  ⟨_, d.id _, fun j => ((p.film j).id X).symm⟩

@[instance_reducible]
def clip : p.glass.Clip where
  base _ := t.app _
  atV j _ := (p.cut j).app _
  commute {j _} := (p.cut j).natural
  follows := p.follows

@[instance_reducible]
def piece (x : Mount e) : p.glass.Piece :=
  p.glass.piece x.q

theorem thin {x : Mount e} (h : t.app x.obj = 0) :
    p.clip.Narrow (p.piece x) :=
  scale_narrow t x.q h

abbrev Thread := Glass.Thread p.clip

def Values (x : Mount e) (i : p.Slot) :=
  (p.piece x).out i

theorem generates {s : Stock e d} (hs : s.Full) (h : ∀ i, (p.film i).Redeems s) :
    p.glass.Generates := by
  intro X S
  obtain ⟨a,ha,rfl⟩ := hs.generate S
  exact ⟨fun j => (p.film j).sp a, ⟨a,hs.ok ha,fun _ => rfl⟩,fun j => h j ha⟩

abbrev Arr (i j : p.Slot) :=
  ∀ X, Mor ((p.film i).v X) ((p.film j).v X)

def linkZero (i j) : p.glass.Link i j where
  edge _ := 0
  respects _ _ := by simp
  comm _ _ := by simp

instance (i j : p.Slot) : Inhabited (p.Thread i j) := ⟨(p.linkZero i j).thread p.clip⟩

variable {p} {i j k : p.Slot}

def Line (l : p.Arr i j) :=
  ∀ ⦃X Y⦄ ⦃f : b.Arr X Y⦄, d.ok f →
    (p.film i).sp f ≫ₐ l Y = l X ≫ₐ (p.film j).sp f

open Classical in
def link (l : p.Arr i j) : p.glass.Link i j :=
  if h : ∃ a : p.glass.Link i j, a.edge = l then h.choose else p.linkZero i j

def thread (l : p.Arr i j) : p.Thread i j := (link l).thread p.clip

variable {l : p.Arr i j}

theorem Line.edge (h : Line l) (g : p.glass.Generates) :
    (link l).edge = l := by
  have c {X Y} (f : ∀ j, Mor (p.glass.atV j X) (p.glass.atV j Y)) (hf : p.glass.Dye f) :
      f i ≫ₐ l Y = l X ≫ₐ f j := by
    obtain ⟨_,ha,eq⟩ := hf
    rw [eq,eq]
    exact h ha
  have e : ∃ a : p.glass.Link i j, a.edge = l := by
    refine ⟨⟨l, ?_, c⟩, rfl⟩
    intro X S
    obtain ⟨f,hf,hr⟩ := g X S
    rw [← hr, ← hr, ← Mor.range_seq, c f hf, Mor.range_seq]
    exact Mor.push_le_range ..
  rw [link,dite_eq_left e]
  exact e.choose_spec

structure Chain (l : p.Arr i j) (r : p.Arr j k) : Prop where
  left : Line l
  right : Line r
  short (X) : ShortExactA (l X) (r X)
  scale (X) :
    (p.glass.w j X).scale = (p.glass.w i X).scale + (p.glass.w k X).scale

variable (g : p.glass.Generates)
include g

theorem Chain.short_link {r : p.Arr j k} (h : Chain l r) (x) :
    ShortExactA ((link l).map x) ((link r).map x) :=
  (link l).shortExact g (link r) x (by rw [h.left.edge g,h.right.edge g]; exact h.short _) (h.scale _)

theorem epic (h : Line l) (e : ∀ X, (l X).Epic) (x) :
    ((link l).map x).Epic :=
  ((link l).square x).epic (by
    rw [← (x.paints _).hi, ← (x.paints _).hi, (link l).push g]
    rw [h.edge g]; exact e _)

omit g

def Exact (f : p.Thread i j) (r : p.Thread j k) :=
  ∀ ⦃x : Mount e⦄ (h : t.app x.obj = 0),
    ShortExactA (f.map (p.thin h)) (r.map (p.thin h))

def Via (f : p.Thread i k) (j : p.Slot) :=
  ∃ u : p.Thread i j, ∃ v : p.Thread j k,
    ∀ ⦃x : Mount e⦄ (h : t.app x.obj = 0), u.map (p.thin h) ≫ₐ v.map (p.thin h) = f.map (p.thin h)

def Near (l : p.Arr i j) (r : p.Arr i k) :=
  ∀ X, (l X).ker ⊓ ((p.cut i).app _).ker ≤ (r X).ker

include g

theorem Chain.exact {r : p.Arr j k} (h : Chain l r) : Exact (thread l) (thread r) :=
  fun _ _ => h.short_link g _

theorem via (c : p.glass.Cogenerates)
    {a} {l : p.Arr i k} {f : p.Arr a i} {r : p.Arr a j} {s : p.Arr a k}
    (hl : Line l) (hf : Line f) (hr : Line r) (hs : Line s)
    (ef : ∀ X, (f X).Epic) (er : ∀ X, (r X).Epic) (hfr : Near f r) (hrs : Near r s)
    (he : ∀ X, f X ≫ₐ l X = s X) : Via (thread l) j := by
  have u : Glass.NarrowCross p.clip (link f) (link r) :=
    ⟨fun X => by rw [hf.edge g,hr.edge g]; exact hfr X, epic g hf ef⟩
  have v : Glass.NarrowCross p.clip (link r) (link s) :=
    ⟨fun X => by rw [hr.edge g,hs.edge g]; exact hrs X, epic g hr er⟩
  refine ⟨_,_,fun _ h => u.triangle c v (link l) (p.thin h) ?_⟩
  rw [hf.edge g,hl.edge g,hs.edge g,he]

end Book
end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Change of assembly scale

Strict change-of-scale functor on bulk and foyer, also allowing
reindexing and exact maps on coefficients at the same time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open Filter
open scoped Ac ENNReal Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {H : I → Heart} {D : J → Heart}

/-- Strict componentwise change of assembly. -/
structure Verse (m : Air U H) (n : Air V D) where
  r : J → I
  cell (j) : AF (H (r j)).C (D j).C
  cell_exact (j) : (cell j).Exact
  scale : ℝ
  nonneg : 0 ≤ scale
  mass (X) : n.plan.mass (fun j => cell j (X (r j))) = ENNReal.ofReal scale * m.plan.mass X

namespace Verse

variable (m : Air U H) (n : Air V D)

@[instance_reducible]
def standard (r : J → I) (hr : Tendsto r V.f U.f)
    (f : ∀ j, AF (H (r j)).C (D j).C) (s : J → ℝ)
    (hf : ∀ j, (f j).Scales (s j))
    (a : ℝ) (ha : 0 < a) (t : J → ℝ) (ht : Tendsto t V.f (𝓝 a))
    (h : ∀ᶠ j in V.f, n.factor j * s j = t j * m.factor (r j)) :
    Verse m n where
  r := r
  cell := f
  cell_exact j := (hf j).exact
  scale := a
  nonneg := ha.le
  mass X := by
    refine tendsto_nhds_unique (n.plan.tendsto_mass _) ?_
    refine (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal ht)
      (Or.inl (by simpa using ha))
      ((m.plan.tendsto_mass X).comp hr) (.inr ENNReal.ofReal_ne_top)).congr' ?_
    filter_upwards [h, ht.eventually (le_mem_nhds ha)] with j hj hj'
    simp only [Function.comp_apply, Bulk.plan, UFrame.huge_weight, Bulk.weight,
      Length.eScale_apply, Length.en_apply, (hf j).len_mul]
    rw [ENNReal.ofReal_mul (hf j).nonneg, ← mul_assoc, ← ENNReal.ofReal_mul hj',
      ← hj, ENNReal.ofReal_mul (n.nonneg j), mul_assoc]

variable {m n} (v : Verse m n)

def first (j) : AF m.plan.Seq (D j).C :=
  (m.plan.eval (v.r j)).seq (v.cell j)

variable [Serre.Available.{0}]

@[instance_reducible]
def seq : AF m.plan.Seq n.plan.cat :=
  n.plan.into v.first (fun _ => trivial)

theorem seq_exact : v.seq.Exact :=
  n.plan.into_exact _ _ (.of_forall fun j =>
    (m.plan.eval_exact (v.r j)).seq (v.cell_exact j))

theorem inverts : v.seq.Inverts m.plan.negligible.Weak := by
  refine Serre.inverts v.seq_exact fun X h => elen_faithful _ _ ?_
  exact (v.mass _).trans (mul_eq_zero_of_right _ h)

@[instance_reducible]
def af : AF m.plan.cat n.plan.cat :=
  m.plan.desc _ v.inverts

theorem exact : v.af.Exact := m.plan.desc_exact _ _ v.seq_exact

theorem elen_af (X) :
    elen n.plan.cat (v.af X) = ENNReal.ofReal v.scale * elen m.plan.cat X :=
  v.mass _

theorem map (X Y) (f) :
    v.af.map (m.plan.map X Y f) =
    n.plan.map _ _ fun j => (v.cell j).map (f (v.r j)) :=
  m.plan.desc_map _ _ X Y f

theorem sub (X) (S) :
    v.af.sub (m.plan.sub X S) =
    n.plan.sub (v.af X) fun j => (v.cell j).sub (S (v.r j)) :=
  (m.plan.desc_sub _ _ X S).trans ((n.plan.into_sub v.first _ _).trans
    (n.plan.sub_congr _ fun j =>
      ((m.plan.eval_exact (v.r j)).seq_sub (v.cell j) _).trans
        (congrArg (v.cell j).sub (m.plan.eval_rawSub X S (v.r j)))))

theorem bipIso (X Y) :
    (v.af.bipIso X Y).hom =
    n.plan.map _ _ fun j => ((v.cell j).bipIso _ _).hom := by
  apply bip.ext_in
  · erw [AF.bipIso_hom_fst, ← m.plan.map_fst, ← n.plan.map_fst,
      ← n.plan.map_seq, map]
    exact n.plan.map_congr _ _ fun j => ((v.cell j).bipIso_hom_fst ..).symm
  · erw [AF.bipIso_hom_snd, ← m.plan.map_snd, ← n.plan.map_snd,
      ← n.plan.map_seq, map]
    exact n.plan.map_congr _ _ fun j => ((v.cell j).bipIso_hom_snd ..).symm

theorem sq (X Y) (q) :
    v.exact.sq (m.plan.sq X Y q) =
    n.plan.sq _ _ fun j => (v.cell_exact j).sq (q (v.r j)) := by
  erw [← Sq.rel_inj, v.exact.sq_rel, ULPlan.sq_rel, ULPlan.sq_rel, v.sub, v.bipIso]
  erw [← ULPlan.sub_push]
  exact n.plan.sub_congr _ fun j => ((v.cell_exact j).sq_rel _).symm

@[instance_reducible]
def aisle : AF (atrium m.plan.cat).C (atrium n.plan.cat).C :=
  (foyer _).lift ((foyer _).incl.seq v.af) (fun x => by
    change elen n.plan.cat (v.af x.1) ≠ ⊤
    rw [elen_af]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top x.2)

theorem scales : v.aisle.Scales v.scale where
  nonneg := v.nonneg
  exact := by
    intro X Y Z f g h
    have t := v.exact ((foyer m.plan.cat).incl_exact h)
    exact ⟨t.monic, t.exact, t.epic⟩
  len_mul x := by
    change (elen _ (v.af x.1)).toReal = _ * (elen _ x.1).toReal
    rw [v.elen_af,ENNReal.toReal_mul, ENNReal.toReal_ofReal v.nonneg]

end Verse
end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Slot towers

A row of books gives a range of related reels. We assemble them also
at common length units. On narrow strips, comparisons of slots induce
natural transformations at these readings.

In particular, factorizations of slot links by prolongation are
inherited by readings. This works even when the auxiliary thick slot
used by prolongation has unbounded relative size.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D}
variable {p : Paper R} {s : p.Storage}
variable {t : ∀ i, Scale (H i).C}

structure Tower (e : ∀ i, (b i).Eye (H i))
    (_m : Air U H) (p : Paper R) (_n : Air U D)
    (t : ∀ i, Scale (H i).C) where
  book (i) : Book (e i) (p.ink i).toMedium (t i) (D i)

namespace Tower

variable (P : Tower e m p n t)

abbrev Path := ∀ i, (P.book i).Slot

structure Step where
  slot : P.Path
  air : Air U D
  level (X : ∀ i, (b i).N) :
    m.Flat air (fun i => ((P.book i).glass.w (slot i) (X i)).scale)
  scale : ℝ
  pos : 0 < scale
  ratio : ∃ f : I → ℝ, Tendsto f U.f (𝓝 scale) ∧
    ∀ᶠ i in U.f, n.factor i = f i * air.factor i

@[instance_reducible]
def piece (x : Strip e m) : Glass.PieceSeq (fun i => (P.book i).glass) :=
  fun i => (P.book i).piece (x i)

@[instance_reducible]
def ribbon {x y : Strip e m} {a} (ha : x.Good p y a) :
    Glass.Ribbon (fun i => (P.book i).clip) (P.piece x) (P.piece y) :=
  fun i => {
    arr := (e i).map (a i)
    atR j := ((P.book i).film j).sp (a i)
    comm := ((t i).natural _).symm
    follows j := ((P.book i).film j).follows (ha i)
    dye := ⟨a i,ha i,fun _ => rfl⟩ }

namespace Step

variable {P} (z : P.Step)

@[instance_reducible]
def reel : Reel e m p z.air :=
  ⟨fun i => (P.book i).film (z.slot i), z.level⟩

@[instance_reducible]
def boost : Verse z.air n :=
  .standard _ _ id tendsto_id (fun _ => AF.id _) (fun _ => 1)
    (fun _ => AF.scales_id _) z.scale z.pos _ z.ratio.choose_spec.1
    (z.ratio.choose_spec.2.mono fun _ h => (mul_one _).trans h)

theorem bright : Glass.Bright (fun i => (P.book i).glass) m n z.slot := by
  obtain ⟨f,h,c⟩ := z.ratio
  intro X
  obtain ⟨a,ha⟩ := exists_gt z.scale
  refine ⟨a,?_⟩
  filter_upwards [c,h.eventually (ge_mem_nhds ha),z.level X] with i e h u
  rw [e,mul_assoc,u]
  exact mul_le_mul_of_nonneg_right h (m.nonneg _)

variable [Serre.Available.{0}]

def run (q : Salon e m s) : AF q.cat (atrium n.plan.cat).C :=
  (q.realize z.reel).seq z.boost.aisle

theorem len_run (q : Salon e m s) (x : q.cat) :
    len _ (z.run q x) = z.scale * len _ (q.home x) :=
  (z.boost.scales.len_mul _).trans (congrArg (z.scale * ·) (q.len_realize ..))

theorem away (x : Strip e m) :
    z.boost.exact.sq (z.reel.q x) = (P.piece x).away n z.slot := by
  exact (z.boost.sq (z.reel.ambient x) (z.reel.read x) (z.reel.plate x).r).trans
    (congrArg (n.plan.sq ((P.piece x).topView n z.slot) ((P.piece x).view n z.slot))
      (funext fun _ => AF.Exact.id_sq _))

theorem square {x y : Strip e m} {f a} (ha : x.Good p y a)
    (hf : x.Fits y a f) :
    ((P.piece x).away n z.slot).Square ((P.piece y).away n z.slot)
      ((P.ribbon ha).view n z.slot) (z.boost.af.map (z.reel.map x y f)) := by
  have u := z.boost.exact.square (z.reel.map_square ha hf)
  rw [away,away,Reel.edge,Verse.map] at u
  exact u

end Step
end Tower

namespace Strip

def Thin (t : ∀ i, Scale (H i).C) (x : Strip e m) :=
  ∀ i, (t i).app (x i).obj = 0

theorem thin_zero (t : ∀ i, Scale (H i).C) :
    Thin t (zero s e m) := by
  intro i
  change (t i).app 0 = 0
  rw [← Mor.aid_seq ((t i).app _)]
  rw [show aid ((AF.id _).obj 0) = 0 from Mor.aid_zero _,Mor.zero_seq]

theorem Thin.plus {x y : Strip e m} (hx : Thin t x) (hy : Thin t y) :
    Thin t (plus s x y) := by
  intro i
  change ((t i).app _ : Mor (bip (x i).obj (y i).obj) _) = 0
  apply bip.ext_out
  · rw [Mor.seq_zero]
    exact ((t i).natural bip.inl).trans (by rw [hx i,Mor.zero_seq])
  · rw [Mor.seq_zero]
    exact ((t i).natural bip.inr).trans (by rw [hy i,Mor.zero_seq])

end Strip

variable [Serre.Available.{0}]

variable (e m s t) in
@[instance_reducible]
def Salon.slender : Salon e m s where
  mem x := (main e m s).mem x ∧ Strip.Thin t x
  zero := ⟨(main e m s).zero,Strip.thin_zero t⟩
  add a b := ⟨(main e m s).add a.1 b.1,a.2.plus b.2⟩
  tame h := h.1

namespace Tower.Step

variable {P : Tower e m p n t} {z u v : P.Step} (s : p.Storage)

local notation "Q" => Salon.slender e m s t

theorem narrow (x : (Q).cat) :
    (P.piece x.1).Narrow (fun i => (P.book i).clip) :=
  fun i => (P.book i).thin (x.2.2 i)

abbrev Band (z u : P.Step) := ∀ i, (P.book i).Thread (z.slot i) (u.slot i)

@[instance_reducible]
def atBand (z u : P.Step) (l : Band z u) : AT (z.run Q) (u.run Q) where
  app x := (P.piece x.1).edge n l (narrow s x)
  natural {x y} f := by
    obtain ⟨a,h,hf⟩ := (show Strip.Visible p x.1 y.1 f.1 from f.2)
    exact (P.ribbon h).natural (fun i => (P.book i).dye_id _) z.bright
      (Sq.Square.carries hf) l (narrow s x) (narrow s y)
      (z.square h hf) (u.square h hf)

theorem short_band (l : Band z u) (r : Band u v)
    (h : ∀ᶠ i in U.f, Book.Exact (l i) (r i)) (x) :
    ShortExactA ((atBand s z u l).app x) ((atBand s u v r).app x) := by
  let y := P.piece x.1
  have a := n.plan.map_short (y.view n z.slot) (y.view n u.slot) (y.view n v.slot)
    (h.mono fun i hi => hi (x.2.2 i))
  exact ⟨a.monic,a.exact,a.epic⟩

theorem via (u : P.Step) (f : Band z v)
    (h : ∀ᶠ i in U.f, Book.Via (f i) (u.slot i)) :
    ∃ α : AT (z.run Q) (u.run Q), ∃ β : AT (u.run Q) (v.run Q),
      ∀ x, α.app x ≫ₐ β.app x = (atBand s z v f).app x := by
  classical
  let l : Band z u := fun i =>
    if a : Book.Via (f i) (u.slot i) then a.choose else default
  let r : Band u v := fun i =>
    if a : Book.Via (f i) (u.slot i) then a.choose_spec.choose else default
  refine ⟨atBand s z u l,atBand s u v r,fun x => ?_⟩
  change (P.piece x.1).edge n l _ ≫ₐ (P.piece x.1).edge n r _ =
    (P.piece x.1).edge n f _
  unfold Glass.PieceSeq.edge
  rw [← n.plan.map_seq]
  exact n.plan.map_congr_ae _ _ (h.mono fun i hi => by
    simp only [l,r,dite_eq_left hi]
    exact hi.choose_spec.choose_spec (x.2.2 i))

end Tower.Step
end OAI.NumberTheory.Langlands.LatticeModifications.Coat
