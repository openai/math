module

public import OAI.NumberTheory.Langlands.Sprig
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Contrast
public import OAI.NumberTheory.Langlands.Cube.Round

/-!
# Kiosk readers

Sheet-indexed families of sleeves on a machine. A kiosk reads not only
at the assembly itself but at any reel, under exactly the same passage
conditions: the assembled map respects the sleeves, and is visible.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open PIT
open scoped Ac

section

variable (C : Ac.{0}) [Abel C] [EMeasured C]

@[instance_reducible]
def foyer : FullSub C where
  mem X := elen C X ≠ ⊤
  zero := by simp
  add h k := by rw [Length.bip]; exact ENNReal.add_ne_top.mpr ⟨h,k⟩

instance : (foyer C).Stable :=
  FullSub.stable_of_chosen _
    (fun f h _ => ne_top_of_le_ne_top h ((elen C).monic_le f.ker.incl_monic))
    (fun f _ h => ne_top_of_le_ne_top h ((elen C).epic_le f.range.proj_epic))

open scoped ENNReal in
def foyerCost : Length (foyer C).cat ℝ≥0∞ where
  toFun X := elen C X.1
  nonneg _ := zero_le
  zero := (elen C).zero
  add s := (elen C).add ((foyer C).incl_exact s)

instance : Measured (foyer C).cat where
  len := (foyerCost C).toReal (fun x => x.2)
  faithful := Length.Faithful.toReal (ℓ := foyerCost C)
    (fun x h => elen_faithful C x.1 h) _

@[instance_reducible]
def atrium [QLinear C] : Heart :=
  { C := (foyer C).cat }

end

variable {I D ι : Type} {U : UFrame I} {M : Machine I}
variable {H L : I → Heart} {e : ∀ i, (M.bench i).Eye (H i)}
variable {m : Air U H} {n : Air U L} {p : Paper M.R}
variable [Serre.Available.{0}]

def Paper.guard (p : Paper M.R) : Guard M :=
  ⟨fun i => (p.ink i).Legal⟩

structure Kiosk (D : Type) (e : ∀ i, (M.bench i).Eye (H i))
    (m : Air U H) (p : Paper M.R) where
  mask (i) : M.Mask i
  store : p.Storage
  ball (x : Sheet M.N D) (i : I) : (H i).C
  clip (x : Sheet M.N D) (i : I) : Sq ((e i).eval ((x.box i).val (M.R i))) (ball x i)
  tame (x : Sheet M.N D) : elen m.plan.cat (m.plan.obj (ball x) trivial) ≠ ⊤

namespace Kiosk

variable (k : Kiosk D e m p) (x y : Sheet M.N D)

@[instance_reducible]
def vine : Vine e M.R :=
  fun i => { packet := x.box i, obj := k.ball x i, clip := k.clip x i }

@[instance_reducible]
def sleeve : Sleeve e m :=
  (k.vine x).sleeve k.store m

abbrev strip := (k.sleeve x).strip

abbrev obj := (k.strip x).obj

def cell (f : MX M x.box y.box) : (k.sleeve x).Cells (k.sleeve y) :=
  fun i => (e i).map (f.val i (k.mask i)).eval

def Sends (f : MX M x.box y.box) (g : Mor (k.obj x) (k.obj y)) :=
  (k.sleeve x).Reads (k.sleeve y) p (k.cell x y f) g

def License (f : MX M x.box y.box) := ∃ g, k.Sends x y f g

open Classical in
def map (f : MX M x.box y.box) : Mor (k.obj x) (k.obj y) :=
  if h : k.License x y f then h.choose else 0

@[instance_reducible]
def passage : Passage M D where
  pass b x y f := k.License x y f ∧ (b = true → k.map x y f = 0)

theorem sends_zero : k.Sends x y 0 0 := by
  have hz : k.cell x y 0 = 0 := by
    funext i
    change (e i).map (Mat.eval 0) = 0
    rw [Mat.eval_zero, (e i).map_zero]
  rw [Sends,hz]
  exact Sleeve.reads_zero ..

theorem sends_id : k.Sends x x (MX.id _ _) (aid _) := by
  have h : (k.sleeve x).total _ (k.cell x x (MX.id _ _)) = aid _ := by
    rw [Sleeve.total, ← ULPlan.map_aid]
    apply congrArg
    funext i
    change (e i).map (Mat.eval (Mat.id _ _ _)) = _
    rw [Mat.eval_id, (e i).map_aid]
    rfl
  exact ⟨by rw [Sleeve.Sends, h]; exact Sq.square_aid _,
    by rw [h]; exact Strip.visible_id ..⟩

variable {k x y} {f : MX M x.box y.box} {g : Mor (k.obj x) (k.obj y)}

theorem License.sends (h : k.License x y f) : k.Sends x y f (k.map x y f) := by
  rw [map, dite_eq_left h]
  exact h.choose_spec

theorem Sends.eq (h : k.Sends x y f g) : k.map x y f = g :=
  Sq.Square.unique (License.sends ⟨g,h⟩).sends h.sends

theorem Sends.pass (h : k.Sends x y f g) : k.passage.pass false x y f :=
  ⟨⟨g,h⟩, by simp⟩

theorem License.visible (h : k.License x y f) :
    (k.strip x).Visible p (k.strip y) (k.map x y f) :=
  h.sends.result

theorem Sends.add {f' g'} (h : k.Sends x y f g) (h' : k.Sends x y f' g') :
    k.Sends x y (f + f') (g + g') := by
  have a : k.cell x y (f + f') = k.cell x y f + k.cell x y f' := by
    funext i
    change (e i).map (Mat.eval (_ + _)) = _
    rw [Mat.eval_add, (e i).map_add]
    rfl
  rw [Sends,a]
  exact Sleeve.Reads.add h h'

theorem Sends.seq {z f' g'} (h : k.Sends x y f g) (h' : k.Sends y z f' g') :
    k.Sends x z (f.seq f') (g ≫ₐ g') := by
  have a : k.cell x z (f.seq f') = fun i => k.cell x y f i ≫ₐ k.cell y z f' i := by
    funext i
    change (e i).map (Mat.eval (Mat.seq _ _)) = _
    rw [Mat.eval_seq, (e i).map_seq]
    rfl
  rw [Sends,a]
  exact Sleeve.Reads.seq h h'

theorem Sends.same {f'} (h : k.Sends x y f g) (hf : f.Same U f') :
    k.Sends x y f' g := by
  have a : (k.sleeve x).total _ (k.cell x y f) =
      (k.sleeve x).total _ (k.cell x y f') :=
    m.plan.map_congr_ae _ _ (hf.mono fun _ hi => by unfold cell; rw [hi])
  exact ⟨by rw [Sleeve.Sends, ← a]; exact h.sends, by rw [← a]; exact h.visible⟩

theorem sends (hf : p.guard.OK U f) (h : (k.sleeve x).Sends _ (k.cell x y f) g) :
    k.Sends x y f g :=
  (k.vine x).reads k.store m (k.vine y) (fun i => f.val i (k.mask i))
    (hf.mono fun _ h => h _) h

variable (k)

@[instance_reducible]
def reader : Reader M D where
  heart := atrium m.plan.cat
  obj x := ⟨k.obj x, k.tame x⟩
  map x y f := k.map x y f

theorem reads (st : Station I) (h : Heading D ι) (u : U = st.U) :
    k.passage.Reads k.reader st h where
  zero x y _ _ := ⟨(k.sends_zero x y).pass, (k.sends_zero x y).eq⟩
  id x _ := ⟨(k.sends_id x).pass, (k.sends_id x).eq⟩
  add _ _ a b :=
    let h := a.1.sends.add b.1.sends
    ⟨h.pass,h.eq⟩
  seq _ _ _ a b :=
    let h := a.1.sends.seq b.1.sends
    ⟨h.pass,h.eq⟩
  kill _ _ a := ⟨a.1.sends.pass,a.2 rfl⟩
  same _ _ a b :=
    let h := a.1.sends.same (u.symm ▸ b)
    ⟨h.pass,h.eq.symm⟩

variable (v : Reel e m p n)

@[instance_reducible]
def turns : Reader M D where
  heart := atrium n.plan.cat
  obj x := ⟨_, (v.elen_read (k.strip x)).trans_ne (k.tame x)⟩
  map x y f := v.map _ _ (k.map x y f)

variable {k} in
theorem Sends.turns (h : k.Sends x y f g) :
    (k.turns v).map x y f = v.map _ _ g :=
  congrArg (v.map _ _) h.eq

theorem reads_turns (st : Station I) (h : Heading D ι) (u : U = st.U) :
    k.passage.Reads (k.turns v) st h where
  zero x y _ _ :=
    let h := k.sends_zero x y
    ⟨h.pass,(h.turns v).trans (v.map_zero ..)⟩
  id x _ :=
    let h := k.sends_id x
    ⟨h.pass,(h.turns v).trans (v.map_id ..)⟩
  add _ _ a b :=
    let h := a.1.sends.add b.1.sends
    ⟨h.pass,(h.turns v).trans (v.map_add a.1.visible b.1.visible)⟩
  seq _ _ _ a b :=
    let h := a.1.sends.seq b.1.sends
    ⟨h.pass,(h.turns v).trans (v.map_seq a.1.visible b.1.visible)⟩
  kill _ _ a :=
    ⟨a.1.sends.pass,(congrArg (v.map _ _) (a.2 rfl)).trans (v.map_zero ..)⟩
  same _ _ a b :=
    let h := a.1.sends.same (u.symm ▸ b)
    ⟨h.pass,(h.turns v).symm⟩

end Kiosk

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Salons

Additive packages of finite strips and visible maps. The generic read
and the specializations are all functors on such a package.
Contrast gives rank tests and exactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open scoped Ac

section

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D}
variable {p : Paper R} {s : p.Storage}
variable [Serre.Available.{0}]

variable (e m s) in
structure Salon extends FullSub (Veil e m s) where
  tame {x : Veil e m s} : mem x → elen m.plan.cat (Strip.obj x) ≠ ⊤

namespace Salon

variable (e m s) in
@[instance_reducible]
def main : Salon e m s where
  mem x := elen m.plan.cat (Strip.obj x) ≠ ⊤
  zero := show elen m.plan.cat 0 ≠ ⊤ from by simp
  add {x y} a b :=
    show elen m.plan.cat (bip (Strip.obj x) (Strip.obj y)) ≠ ⊤ from by
      rw [Length.bip]; exact ENNReal.add_ne_top.mpr ⟨a,b⟩
  tame h := h

variable (q : Salon e m s)

@[instance_reducible]
def home : AF q.cat (atrium m.plan.cat).C :=
  (foyer _).lift (q.incl.seq (veilHome ..)) (fun x => q.tame x.2)

def realize (v : Reel e m p n) : AF q.cat (atrium n.plan.cat).C :=
  (foyer _).lift (q.incl.seq (v.af s)) (fun x =>
    (v.elen_read _).trans_ne (q.tame x.2))

theorem faithful : q.home.Faithful := fun _ _ _ _ => Subtype.ext

variable (v : Reel e m p n)

theorem len_realize (x) :
    len _ (q.realize v x) = len _ (q.home x) :=
  congrArg ENNReal.toReal (v.elen_read _)

variable {J : I → Heart} {o : Air U J} {P : Program e m p o} {full : Prop}

theorem contrast (h : P.Contrast v full)
    {x y z : q.cat} {f : Mor x y} {g : Mor y z} (hfg : f ≫ₐ g = 0)
    (ends : ∀ i, ExactA ((q.realize (P.play i)).map f) ((q.realize (P.play i)).map g)) :
    ExactA ((q.realize v).map f) ((q.realize v).map g) :=
  h.exact (r := x.1) (s := y.1) (t := z.1) (f := f.1) (g := g.1)
    f.2 g.2 (q.tame y.2) (Subtype.mk.inj hfg) ends

end Salon
end

namespace Kiosk

open PIT

variable {I D ι : Type} {U : UFrame I} {M : Machine I}
variable {H L : I → Heart} {e : ∀ i, (M.bench i).Eye (H i)}
variable {m : Air U H} {n : Air U L} {p : Paper M.R}
variable [Serre.Available.{0}]

variable (k : Kiosk D e m p)

theorem visible (x y : Sheet M.N D) (f : MX M x.box y.box) :
    (k.strip x).Visible p (k.strip y) (k.map x y f) := by
  by_cases h : k.License x y f
  · exact h.visible
  rw [map,dite_eq_right h]
  exact Strip.visible_zero ..

/-- The salon displays the kiosk. -/
def Opens (q : Salon e m k.store) := ∀ x, q.mem (k.strip x)

theorem main : k.Opens (Salon.main ..) := fun _ => k.tame _

namespace Opens

variable {k} {q} (h : k.Opens q)

@[instance_reducible]
def obj (x : Sheet M.N D) : q.cat := ⟨k.strip x, h x⟩

@[instance_reducible]
def map (x y) (f : MX M x.box y.box) : Mor (h.obj x) (h.obj y) :=
  ⟨k.map x y f, k.visible x y f⟩

@[instance_reducible]
def reader (L : Heart) (F : AF q.cat L.C) : Reader M D where
  heart := L
  obj x := F (h.obj x)
  map x y f := F.map (h.map x y f)

theorem reader_home : h.reader _ q.home = k.reader := rfl

theorem reader_reel (v : Reel e m p n) : h.reader _ (q.realize v) = k.turns v := rfl

end Opens
end Kiosk

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Contrast for kiosks

Exactness of a cubical assay in a specialized reader, given
contrast against a family of reels where the assay is known.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk

open PIT Cube
open scoped Ac

variable {I D ι : Type} {U : UFrame I} {M : Machine I}
variable {H L : I → Heart} {e : ∀ i, (M.bench i).Eye (H i)}
variable {m : Air U H} {n : Air U L} {p : Paper M.R}
variable [Serre.Available.{0}]

variable (k : Kiosk D e m p) {d : ℕ} (X : Board M D d) (j : ℕ)

def Heard :=
  ∀ s t (a : Edge s t), level t = j ∨ level s = j →
    k.License (X.obj s) (X.obj t) (X.map a.le)

theorem heard (h : k.passage.Cube X) : k.Heard X j :=
  fun _ _ _ _ => (h _ _ _).1

namespace Opens

variable {k} {q} (h : k.Opens q) (X : Board M D d) (j : ℕ)

def wire (s) := h.obj (X.obj s)

def edge (s t) (a : Edge s t) : Mor (h.wire X s) (h.wire X t) :=
  h.map _ _ (X.map a.le)

theorem pair (hh : k.Heard X j) (hc : X.Comm U) :
    Round.Pair (h.wire X) (h.edge X) j := by
  cases j with
  | zero => exact Round.pair_zero ..
  | succ j =>
    refine Round.diff_sq _ _ ?_
    intro s t
    by_cases l : s.val ≤ t.val
    · refine ⟨h.map _ _ (X.map l), ?_⟩
      intro u a b
      have f := hh _ _ a (.inl u.2)
      have g := hh _ _ b (.inr u.2)
      exact Subtype.ext (((f.sends.seq g.sends).same (hc.seq ..)).eq.symm)
    · exact ⟨0,fun _ a b => (l (a.le.trans b.le)).elim⟩

theorem clear (hh : k.Heard X j) (hc : X.Comm U) (L : Heart) (F : AF q.cat L.C) :
    (h.reader L F).Clear X j ↔
      ExactA (F.map (Round.incoming _ (h.edge X) j)) (F.map (diff _ (h.edge X) j)) :=
  (h.pair X j hh hc).test F

end Opens

variable {J : I → Heart} {o : Air U J} {P : Coat.Program e m p o} {full : Prop}
variable (v : Reel e m p n)

theorem contrast_clear (hh : k.Heard X j) (hc : X.Comm U)
    (c : P.Contrast v full)
    (ends : ∀ i, (k.turns (P.play i)).Clear X j) :
    (k.turns v).Clear X j := by
  have h := k.main
  rw [← h.reader_reel, h.clear _ _ hh hc]
  apply Salon.contrast _ v c (h.pair _ _ hh hc)
  intro i
  exact (h.clear _ _ hh hc _ _).mp (ends i)

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk
