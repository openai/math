module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatMat
public import OAI.NumberTheory.Langlands.LatticeModifications.CoatLight

/-!
# Specialization of visible subquotients

Across a measured assembly, a sequence of mounts (`Strip`) gives an
overall chart. Call an arrow of outputs visible if it has an
ambient inked representative **with respect to this chart**. We show
specialization rules on raw ambient arrows yield a functor on these
visible maps, preserving lengths and giving rank bounds. Notably there
is no need to lift an output arrow to output arrows in the components.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open Filter
open scoped Ac

section

variable {b : Bench}
variable {H : Heart} (e : b.Eye H)
variable (d : Medium b.A)

/-- A specialization rule on raw ambient arrows. -/
structure Film (D : Heart) where
  v : b.N → D.C
  wash (X) : Wash (e.eval X) (v X)
  sp {X Y} : b.Arr X Y → Mor (v X) (v Y)
  follows {X Y} {a : b.Arr X Y} : d.ok a → (wash X).Follows (wash Y) (e.map a) (sp a)
  add {X Y} {a a' : b.Arr X Y} :
    d.ok a → d.ok a' → sp (a + a') = sp a + sp a'
  seq {X Y Z} {a : b.Arr X Y} {a' : b.Arr Y Z} :
    d.ok a → d.ok a' → sp (a ≫ₐ a') = sp a ≫ₐ sp a'
  id (X) : sp (aid (b.F X)) = aid _

end

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable (e : ∀ i, (b i).Eye (H i))
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}

abbrev Air (U : UFrame I) (H : I → Heart) := Bulk U (fun i => (H i).C)

variable (m : Air U H)

/-- A sequence of mounts for assembly by m. -/
@[instance_reducible] def Strip (_m : Air U H) := ∀ i, Mount (e i)

/-- Coats and inks for raw bench families. -/
structure Paper (R : ∀ i, Graded (b i).N G) where
  coat (i) : Coat (R i)
  ink (i) : (coat i).Ink (b i).A

variable (p : Paper R)

/-- A row of films calibrated to the assembly scales (a reading). -/
structure Reel (n : Air U D) where
  film (i) : Film (e i) (p.ink i).toMedium (D i)
  level (X : ∀ i, (b i).N) : m.Flat n (fun i => ((film i).wash (X i)).scale)

variable {e m}

namespace Strip

variable (r s t : Strip e m)

/-- A raw ambient arrow family. -/
abbrev Arr := ∀ i, (b i).Arr (r i).wire (s i).wire

/-- It is convenient to require ink everywhere. -/
def Good (a : r.Arr s) : Prop := ∀ i, (p.ink i).ok (a i)

variable [Serre.Available.{0}]

/-- Ambient object in assembly. -/
@[instance_reducible]
def ambient : m.plan.cat := m.obj fun i => (e i).eval (r i).wire

/-- Output object in assembly. -/
@[instance_reducible]
def obj : m.plan.cat := m.obj fun i => (r i).obj

def q : Sq r.ambient r.obj :=
  m.plan.sq _ _ fun i => (r i).q

def edge (a : r.Arr s) : Mor r.ambient s.ambient :=
  m.plan.map _ _ fun i => (e i).map (a i)

def Fits (a : r.Arr s) (f : Mor r.obj s.obj) : Prop :=
  r.q.Square s.q (r.edge s a) f

def Visible (f : Mor r.obj s.obj) : Prop :=
  ∃ a, r.Good p s a ∧ r.Fits s a f

theorem fits (a : r.Arr s) (f : ∀ i, Mor (r i).obj (s i).obj)
    (hf : ∀ᶠ i in U.f, (r i).Fits (s i) (a i) (f i)) :
    r.Fits s a (m.plan.map _ _ f) := by
  rw [Fits, Sq.square_iff, edge, q, q, ULPlan.sq_rel, ULPlan.sq_rel, ← m.plan.map_bip_map,
    ← ULPlan.sub_push]
  exact m.plan.sub_mono_ae _ (hf.mono fun _ h => (Sq.square_iff ..).mp h)

theorem visible (f : ∀ i, Mor (r i).obj (s i).obj)
    (hf : ∀ᶠ i in U.f, (p.ink i).Visible (r i) (s i) (f i)) :
    r.Visible p s (m.plan.map _ _ f) := by
  classical
  let a : r.Arr s := fun i => if h : (p.ink i).Visible (r i) (s i) (f i) then h.choose else 0
  refine ⟨a, fun i => ?_, r.fits s a f ?_⟩
  · unfold a
    split
    · rename_i h; exact h.choose_spec.1
    · exact (p.ink i).zero
  · filter_upwards [hf] with i hi
    simpa [a, hi] using hi.choose_spec.2

variable {r s t p}
variable {a a' : r.Arr s} {f f' : Mor r.obj s.obj} {j : s.Arr t} {g : Mor s.obj t.obj}

theorem Fits.seq (hf : r.Fits s a f) (hg : s.Fits t j g) :
    r.Fits t (fun i => a i ≫ₐ j i) (f ≫ₐ g) := by
  simp only [Fits, edge, Bench.Eye.map_seq]
  rw [m.plan.map_seq _ s.ambient]
  exact Sq.Square.seq hf hg

theorem Fits.add (hf : r.Fits s a f) (hf' : r.Fits s a' f') :
    r.Fits s (fun i => a i + a' i) (f + f') := by
  simp only [Fits, edge, Bench.Eye.map_add, ULPlan.map_add]
  exact Sq.Square.add hf hf'

theorem Fits.neg (hf : r.Fits s a f) : r.Fits s (fun i => -a i) (-f) := by
  simp only [Fits, edge, Bench.Eye.map_neg, ULPlan.map_neg]
  exact Sq.Square.neg hf

theorem Visible.seq (hf : r.Visible p s f) (hg : s.Visible p t g) :
    r.Visible p t (f ≫ₐ g) := by
  obtain ⟨_,u,hf⟩ := hf
  obtain ⟨_,v,hg⟩ := hg
  exact ⟨_, fun i => (p.ink i).seq (u i) (v i), hf.seq hg⟩

theorem Visible.add (hf : r.Visible p s f) (hf' : r.Visible p s f') :
    r.Visible p s (f + f') := by
  obtain ⟨_,u,hf⟩ := hf
  obtain ⟨_,v,hf'⟩ := hf'
  exact ⟨_, fun i => (p.ink i).add (u i) (v i), hf.add hf'⟩

theorem Visible.neg (hf : r.Visible p s f) : r.Visible p s (-f) := by
  obtain ⟨_,u,hf⟩ := hf
  exact ⟨_, fun i => (p.ink i).neg (u i), hf.neg⟩

variable (p r s)

theorem fits_id : r.Fits r (fun _ => aid _) (aid _) := by
  simp only [Fits, edge, Bench.Eye.map_aid]
  exact Sq.square_aid _

theorem visible_id : r.Visible p r (aid _) :=
  ⟨_, fun i => (p.ink i).id _, r.fits_id⟩

theorem visible_zero : r.Visible p s 0 := by
  rw [← m.plan.map_zero]
  exact r.visible p s _ (Eventually.of_forall fun i => (p.ink i).visible_zero ..)

end Strip

namespace Reel

variable {n : Air U D} {p} (v : Reel e m p n)
variable [Serre.Available.{0}]
variable (r s t : Strip e m)

@[instance_reducible]
def ambient : n.plan.cat :=
  n.obj fun i => (v.film i).v (r i).wire

def edge (a : r.Arr s) : Mor (v.ambient r) (v.ambient s) :=
  n.plan.map _ _ fun i => (v.film i).sp (a i)

@[instance_reducible]
def rinse : m.Rinse n where
  X := r.ambient
  Y := v.ambient r
  w i := (v.film i).wash (r i).wire
  bound := (v.level _).rises

@[instance_reducible]
def read : n.plan.cat :=
  n.obj fun i => ((v.film i).wash _).piece (r i).q

@[instance_reducible]
def plate : (v.rinse r).Chart where
  A := r.obj
  B := v.read r
  q i := (r i).q
  r i := ((v.film i).wash _).chart (r i).q
  paints _ := Wash.paints ..

def q : Sq (v.ambient r) (v.read r) := (v.plate r).away

theorem plate_level : (v.plate r).piece.Level :=
  v.level _

theorem elen_read :
    elen n.plan.cat (v.read r) = elen m.plan.cat r.obj :=
  (v.plate_level r).len

def Plays (f : Mor r.obj s.obj) (f' : Mor (v.read r) (v.read s)) : Prop :=
  ∃ a, r.Good p s a ∧ r.Fits s a f ∧
    (v.q r).Square (v.q s) (v.edge r s a) f'

variable {r s t}

theorem tracks {a : r.Arr s} (ha : r.Good p s a) :
    (v.rinse r).Tracks (v.rinse s) (r.edge s a) (v.edge r s a) :=
  (v.rinse _).tracks _ _ _ (Eventually.of_forall fun i => (v.film i).follows (ha i))

theorem carries {a : r.Arr s} {f} (ha : r.Good p s a) (hf : r.Fits s a f) :
    (v.q r).Carries (v.q s) (v.edge r s a) :=
  (v.plate r).carries (v.plate s) (v.tracks ha) (Sq.Square.carries hf)

theorem exists_plays {f} (hf : r.Visible p s f) : ∃ f', v.Plays r s f f' := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨_, a, ha, h, (v.carries ha h).square⟩

variable {v} {f g : Mor r.obj s.obj} {f' g' : Mor (v.read r) (v.read s)}

theorem Plays.tracks (h : v.Plays r s f f') :
    (v.plate r).piece.Tracks (v.plate s).piece f f' := by
  obtain ⟨_,ha,h,h'⟩ := h
  exact (v.plate r).tracks (v.plate s) (v.tracks ha) h h'

theorem Plays.add (h : v.Plays r s f f') (k : v.Plays r s g g') :
    v.Plays r s (f + g) (f' + g') := by
  obtain ⟨a,u,h,h'⟩ := h
  obtain ⟨b,w,k,k'⟩ := k
  refine ⟨_, fun i => (p.ink i).add (u i) (w i), h.add k, ?_⟩
  simp only [edge, fun i => (v.film i).add (u i) (w i), ULPlan.map_add]
  exact h'.add k'

theorem Plays.seq {g g'} (h : v.Plays r s f f') (k : v.Plays s t g g') :
    v.Plays r t (f ≫ₐ g) (f' ≫ₐ g') := by
  obtain ⟨a,u,h,h'⟩ := h
  obtain ⟨b,w,k,k'⟩ := k
  refine ⟨_, fun i => (p.ink i).seq (u i) (w i), h.seq k, ?_⟩
  simp only [edge, fun i => (v.film i).seq (u i) (w i)]
  rw [n.plan.map_seq _ (v.ambient s)]
  exact h'.seq k'

theorem Plays.visible (h : v.Plays r s f f') : r.Visible p s f := by
  obtain ⟨a,u,h,-⟩ := h
  exact ⟨a,u,h⟩

theorem Plays.unique (h : v.Plays r s f f') (k : v.Plays r s f g') :
    f' = g' := by
  obtain ⟨z,w⟩ := v.exists_plays h.visible.neg
  apply add_left_cancel (a := z)
  exact ((w.add h).tracks.zero (neg_add_cancel f)).trans
    ((w.add k).tracks.zero (neg_add_cancel f)).symm

variable (v r s)

/-- Specialization of output arrows, only specified on visible arrows. -/
def map (f : Mor r.obj s.obj) : Mor (v.read r) (v.read s) :=
  open Classical in
  if h : r.Visible p s f then (v.exists_plays h).choose else 0

theorem plays_id : v.Plays r r (aid _) (aid _) := by
  refine ⟨_, fun i => (p.ink i).id _, r.fits_id, ?_⟩
  simp only [edge, Film.id]
  exact Sq.square_aid _

variable {r s}

theorem plays_map (hf : r.Visible p s f) : v.Plays r s f (v.map r s f) := by
  rw [map, dite_eq_left hf]
  exact Exists.choose_spec _

theorem map_eq (h : v.Plays r s f f') : v.map r s f = f' :=
  (v.plays_map h.visible).unique h

theorem map_id (r : Strip e m) : v.map r r (aid _) = aid _ :=
  v.map_eq (v.plays_id r)

theorem map_zero (r s : Strip e m) : v.map r s 0 = 0 :=
  (v.plays_map (r.visible_zero p s)).tracks.zero rfl

theorem map_seq {g} (hf : r.Visible p s f) (hg : s.Visible p t g) :
    v.map r t (f ≫ₐ g) = v.map r s f ≫ₐ v.map s t g :=
  v.map_eq ((v.plays_map hf).seq (v.plays_map hg))

theorem map_add (hf : r.Visible p s f) (hg : r.Visible p s g) :
    v.map r s (f + g) = v.map r s f + v.map r s g :=
  v.map_eq ((v.plays_map hf).add (v.plays_map hg))

theorem map_square {a} (ha : r.Good p s a) (hf : r.Fits s a f) :
    (v.q r).Square (v.q s) (v.edge r s a) (v.map r s f) := by
  have h := (v.carries ha hf).square
  rwa [v.map_eq ⟨a,ha,hf,h⟩]

theorem map_bound (hf : r.Visible p s f) :
    (elen n.plan.cat).rk (v.map r s f) ≤ (elen m.plan.cat).rk f :=
  (v.plays_map hf).tracks.rk_le (v.plate_level _)

end Reel

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# The visible additive category

When there are visible biproducts in component wires, strips with visible
arrows form an additive category. Any reel is a representation, preserving
object lengths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open scoped Ac

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}

abbrev Paper.Storage (p : Paper R) := ∀ i, (p.ink i).Adder

namespace Strip

open CategoryTheory.Langlands

variable (s : p.Storage)

abbrev two : Fidx := .sum .one .one

@[instance_reducible] def pairBP {C : Ac} (X : two → C) : BiproData X where
  obj := bip (X (.inl ())) (X (.inr ()))
  incl
    | .inl _ => bip.inl
    | .inr _ => bip.inr
  proj
    | .inl _ => bip.fst
    | .inr _ => bip.snd
  diag := by rintro (_|_) <;> simp
  off := by rintro (_|_) (_|_) h <;> first | exact (h rfl).elim | simp
  ext_out h := bip.ext_out (h (.inl ())) (h (.inr ()))

@[instance_reducible]
def zero (e : ∀ i, (b i).Eye (H i)) (m : Air U H) : Strip e m :=
  fun i => (s i).gather .zero Empty.elim (BiproData.empty (ι := Empty) _)

variable (x y : Strip e m)

@[instance_reducible]
def pair (i : I) : two → Mount (e i)
  | .inl _ => x i
  | .inr _ => y i

@[instance_reducible]
def plus : Strip e m :=
  fun i => (s i).gather two (pair x y i) (pairBP _)

variable [Serre.Available.{0}]

theorem visible_fst : (plus s x y).Visible p x (bip.fst (X := x.obj) (Y := y.obj)) :=
  visible p (plus s x y) x (fun _ => bip.fst)
    (Filter.Eventually.of_forall fun i => (s i).visible_proj two (pair x y i) _ (.inl ()))

theorem visible_snd : (plus s x y).Visible p y (bip.snd (Y := y.obj) (X := x.obj)) :=
  visible p (plus s x y) y (fun _ => bip.snd)
    (Filter.Eventually.of_forall fun i => (s i).visible_proj two (pair x y i) _ (.inr ()))

theorem visible_inl : x.Visible p (plus s x y) (bip.inl (Y := y.obj)) :=
  visible p x (plus s x y) (fun _ => bip.inl)
    (Filter.Eventually.of_forall fun i => (s i).visible_incl two (pair x y i) _ (.inl ()))

theorem visible_inr : y.Visible p (plus s x y) (bip.inr (X := x.obj)) :=
  visible p y (plus s x y) (fun _ => bip.inr)
    (Filter.Eventually.of_forall fun i => (s i).visible_incl two (pair x y i) _ (.inr ()))


variable (p)
def paths : AddSubgroup (Mor x.obj y.obj) where
  carrier := {f | x.Visible p y f}
  add_mem' := Visible.add
  zero_mem' := visible_zero ..
  neg_mem' := Visible.neg

end Strip

variable [Serre.Available.{0}]
variable (e m) (s : p.Storage)

/-- Visible category. -/
def Veil : Ac where
  Carrier := Strip e m
  Hom x y := Strip.paths p x y
  id x := ⟨aid x.obj, x.visible_id p⟩
  seq f g := ⟨f.1 ≫ₐ g.1, Strip.Visible.seq f.2 g.2⟩
  id_seq f := Subtype.ext (Mor.aid_seq f.1)
  seq_id f := Subtype.ext (Mor.seq_aid f.1)
  seq_assoc f g h := Subtype.ext (Mor.seq_assoc f.1 g.1 h.1)
  add_seq f g h := Subtype.ext (Mor.add_seq f.1 g.1 h.1)
  seq_add f g h := Subtype.ext (Mor.seq_add f.1 g.1 h.1)
  zero := .zero s e m
  id_zero := Subtype.ext (Mor.aid_zero m.plan.cat)
  plus := Strip.plus s
  fst := ⟨_, Strip.visible_fst s _ _⟩
  snd := ⟨_, Strip.visible_snd s _ _⟩
  inl := ⟨_, Strip.visible_inl s _ _⟩
  inr := ⟨_, Strip.visible_inr s _ _⟩
  inl_fst x y := Subtype.ext (bip.inl_fst x.obj y.obj)
  inl_snd x y := Subtype.ext (bip.inl_snd x.obj y.obj)
  inr_fst x y := Subtype.ext (bip.inr_fst x.obj y.obj)
  inr_snd x y := Subtype.ext (bip.inr_snd x.obj y.obj)
  total x y := Subtype.ext (bip.total x.obj y.obj)

def veilHome : AF (Veil e m s) m.plan.cat where
  obj x := Strip.obj x
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {e m}

def Reel.af (v : Reel e m p n) : AF (Veil e m s) n.plan.cat where
  obj x := v.read x
  map {x y} f := v.map x y f.1
  map_aid := v.map_id
  map_seq f g := v.map_seq f.2 g.2
  map_add f g := v.map_add f.2 g.2

end OAI.NumberTheory.Langlands.LatticeModifications.Coat
