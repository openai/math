module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Tunnel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Manifesto
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
import OAI.NumberTheory.Langlands.AG.StampDesc

/-!
# Enlarging the width palette

In a sequence of chamber changes one may want to remember widths from
*every* chamber visited so far. We can carry an augmented palette
along a leg (a tunnel along which lines can be pulled) while keeping
the endpoint model. The augmentation must be a direct summand
extension in the world of positive rates.

If the *next* chamber widths occur as a direct summand of this
endpoint palette already before augmenting, the new augmented palette
is in turn a valid augmentation of them. Thus we can repeat! This is
intended e.g. for ending the leg on joint wall widths (containing
the second chamber widths).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Procession

open AG Lab Counter

variable {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

abbrev Rate (σ τ : Type) := (σ → ℚ) →ₗ[ℚ] (τ → ℚ)

omit [Finite τ] in
lemma via {f : Rate σ τ} (g : (σ → ℝ) →ₗ[ℝ] (τ → ℝ))
    (h : ∀ x, g (qr x) = qr (f x)) (x) : rx f x = g x :=
  congrArg (fun r => Route.vec r x)
    (show Route.ofRat f = Route.ofReal g from Route.ext_qr (by simp) (by simp [h]))

lemma rx_id (x : σ → ℝ) : rx LinearMap.id x = x :=
  congrArg (fun r => Route.vec r x) Route.ofRat_id

omit [Finite ρ] in
lemma rx_comp (g : Rate τ ρ) (f : Rate σ τ) (x) :
    rx (g.comp f) x = rx g (rx f x) :=
  congrArg (fun r => Route.vec r x) (Route.ofRat_comp g f)

/-- Orthant summand. -/
def Strip (e : Rate σ τ) : Prop :=
  (∀ x, 0 ≤ x → 0 ≤ rx e x) ∧
  ∃ r : Rate τ σ, r.comp e = LinearMap.id ∧
    (∀ y, 0 ≤ y → 0 ≤ rx r y) ∧
    (∀ y, 0 ≤ y → rx e (rx r y) ≤ y)

namespace Strip

lemma id : Strip (LinearMap.id : Rate σ σ) := by
  refine ⟨?_,LinearMap.id,rfl,?_,?_⟩ <;> simp [rx_id]

lemma lit {e : Rate σ τ} (he : Strip e) {x} (h : x ≠ 0) : rx e x ≠ 0 := by
  obtain ⟨_,r,hr,-⟩ := he
  intro H
  apply h
  rw [← rx_id x, ← hr, rx_comp, H, map_zero]

lemma comp {e : Rate τ ρ} {f : Rate σ τ} (he : Strip e) (hf : Strip f) : Strip (e.comp f) := by
  obtain ⟨he,r,hr,n,l⟩ := he
  obtain ⟨hf,s,hs,m,k⟩ := hf
  refine ⟨?_,s.comp r, ?_,?_,?_⟩
  · intro x hx; rw [rx_comp]; exact he _ (hf x hx)
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc f e r, hr, LinearMap.id_comp,hs]
  · intro x hx; rw [rx_comp]; exact m _ (n x hx)
  · intro y hy
    rw [rx_comp,rx_comp]
    refine le_trans ?_ (l _ hy)
    rw [← sub_nonneg, ← map_sub]
    exact he _ (sub_nonneg.mpr (k _ (n _ hy)))

open Supply

/-- Including the earlier palette satisfies the width-split condition. -/
lemma extend {F G : Face} (h : F ⊆ G) : Strip (F.extendTo G) := by
  refine ⟨?_, G.extendTo F, ?_, ?_, ?_⟩
  · intro x hx
    rw [Face.rx_extendTo]
    exact Face.extendTo_nonneg hx
  · rw [Face.extendTo_comp _ h,Face.extendTo_self]
  · intro y hy
    rw [Face.rx_extendTo]
    exact Face.extendTo_nonneg hy
  · intro y hy i
    rw [Face.rx_extendTo,Face.rx_extendTo,Face.extendTo_apply,Face.extend_apply]
    split
    · exact (G.extend_val y i).le
    · exact hy i

end Strip

section

variable {K : Type} [CommRing K]

def left : ((σ ⊕ τ) → K) →ₗ[K] (σ → K) := ⟨⟨(· ∘ Sum.inl),fun _ _ => rfl⟩,fun _ _ => rfl⟩
def right : ((σ ⊕ τ) → K) →ₗ[K] (τ → K) := ⟨⟨(· ∘ Sum.inr),fun _ _ => rfl⟩,fun _ _ => rfl⟩

def duo (f : (ρ → K) →ₗ[K] (σ → K)) (g : (ρ → K) →ₗ[K] (τ → K)) :
    (ρ → K) →ₗ[K] ((σ ⊕ τ) → K) where
  toFun x := Sum.elim (f x) (g x)
  map_add' := by
    intro x y; rw [map_add,map_add]; funext i; cases i <;> rfl
  map_smul' := by
    intro x y; rw [map_smul,map_smul]; funext i; cases i <;> rfl

def head : (σ → K) →ₗ[K] ((σ ⊕ τ) → K) := duo LinearMap.id 0

end

omit [Finite τ] in
lemma rx_head (x : σ → ℝ) : rx head x = (head x : (σ ⊕ τ) → ℝ) := by
  apply via
  intro x
  funext i; cases i
  · rfl
  · exact Rat.cast_zero.symm

lemma rx_left (x : σ ⊕ τ → ℝ) : rx left x = left x := via _ (fun _ => rfl) _

lemma Strip.head : Strip (head : Rate σ (σ ⊕ τ)) := by
  refine ⟨?_,left,rfl,?_,?_⟩
  · intro x hx; rw [rx_head]; exact Sum.rec (fun i => hx i) (fun _ => le_rfl)
  · intro x hx; rw [rx_left]; exact fun i => hx _
  · intro x hx; rw [rx_left,rx_head]; exact Sum.rec (fun _ => le_rfl) (fun i => hx _)

omit [Finite τ] in
/-- Extend a positive rate from one side of an orthant split,
keeping the remainder in fresh coordinates. -/
lemma splice {e : Rate σ ρ} (he : Strip e)
    (f : Rate σ τ) (pos : ∀ x, 0 ≤ x → 0 ≤ rx f x) :
    ∃ h : Rate ρ (τ ⊕ ρ),
      h.comp e = head.comp f ∧
      (∀ x, 0 ≤ x → 0 ≤ rx h x) ∧
      ((∀ x, 0 ≤ x → x ≠ 0 → rx f x ≠ 0) →
        ∀ x, 0 ≤ x → x ≠ 0 → rx h x ≠ 0) ∧
      ∀ x, ∃ y, left (rx h x) = rx f y ∧ rx e y + right (rx h x) = x := by
  obtain ⟨_,r,hr,n,l⟩ := he
  let h := duo (f.comp r) (LinearMap.id - e.comp r)
  have H : ∀ x, rx h x =
      duo ((rx f).comp (rx r)) (LinearMap.id - (rx e).comp (rx r)) x := by
    apply via
    intro y
    funext i; cases i with
    | inl i =>
      change rx f (rx r (qr y)) i = qr (f (r y)) i
      rw [rx_qr,rx_qr]
    | inr i =>
      change qr y i - rx e (rx r (qr y)) i = (↑(y i - e (r y) i) : ℝ)
      rw [rx_qr,rx_qr,Rat.cast_sub]; rfl
  refine ⟨h,?_,?_,?_,?_⟩
  · refine LinearMap.ext fun x => ?_
    have t : r (e x) = x := DFunLike.congr_fun hr x
    funext i; cases i with
    | inl i => change f (r (e x)) i = f x i; rw [t]
    | inr i => change e x i - e (r (e x)) i = 0; rw [t,sub_self]
  · intro x hx
    rw [H]
    exact Sum.rec (pos _ (n _ hx)) (sub_nonneg.mpr (l _ hx))
  · intro hf x hx hne hz
    rw [H] at hz
    have a : rx f (rx r x) = 0 := congrArg left hz
    have b : x - rx e (rx r x) = 0 := congrArg right hz
    have t : rx r x = 0 := by_contra fun k => hf _ (n _ hx) k a
    rw [t,map_zero,sub_zero] at b
    exact hne b
  · intro x
    rw [H]
    exact ⟨rx r x,rfl,add_sub_cancel ..⟩

variable {R : Roster} {S : Shape R}

/-- Enlarging a counter with extra widths on the same model.
We keep an orthant split to enable further splicing. -/
structure Plus (q : Counter S σ) where
  w : Type
  [finite : Finite w]
  L : (w → ℝ) →ₗ[ℝ] EPicR q.M.special.gd
  e : Rate σ w
  along : ∀ x, L (rx e x) = q.L x
  split : Strip e

attribute [instance] Plus.finite

namespace Plus

open LinearAlgebra.Langlands

variable {q : Counter S σ} (p : Plus q)

def full : Counter S p.w := {q with L := p.L}

def inc : q.Map p.full := ⟨p.e, .id⟩

def trivial (q : Counter S σ) : Plus q where
  w := σ
  L := q.L
  e := LinearMap.id
  along := by simp only [rx_id, implies_true]
  split := Strip.id

def thenAdd (r : Plus p.full) : Plus q where
  w := r.w
  L := r.L
  e := r.e.comp p.e
  along := by
    intro x
    rw [rx_comp]
    exact (r.along _).trans (p.along x)
  split := r.split.comp p.split

lemma lit : p.inc.Lit := fun _ _ h => p.split.lit h

lemma good : p.inc.Good where
  nonneg := p.split.1 _
  rational := id
  eff := id
  scalar := ⟨1,one_pos,(one_smul _ _).symm⟩
  apart _ _ := id
  triv := by
    intro d w x _ h
    change q.Triv d (p.L (rx p.e w) - q.M.cl x)
    rwa [p.along]
  weak := by
    intro w d h
    change p.L (rx p.e w) - q.M.cl d ∈ q.M.special.gd.weak
    rwa [p.along]

/-- Add fresh coordinates. -/
def extra (q : Counter S σ)
    (L' : (τ → ℝ) →ₗ[ℝ] EPicR q.M.special.gd) : Plus q where
  w := σ ⊕ τ
  L := q.L.comp left + L'.comp right
  e := head
  along := by
    intro x; rw [rx_head]
    change q.L x + L' 0 = q.L x
    rw [map_zero,add_zero]
  split := Strip.head

lemma healthy_extra (L' : (τ → ℝ) →ₗ[ℝ] EPicR q.M.special.gd)
    (hq : q.Healthy)
    (h : ∀ y, 0 ≤ y → L' y ∈ q.M.special.gd.weak) :
    (extra q L').full.Healthy where
  nonempty := hq.nonempty.map Sum.inl
  good := hq.good
  rows := hq.rows
  weak := by
    intro w hw
    exact q.M.special.gd.weak.add_mem
      (@hq.weak (left w) (fun i => hw _)) (h (right w) (fun i => hw _))
  access := by
    obtain ⟨d,hd⟩ := hq.access
    refine ⟨d,?_⟩
    change q.L 1 + L' 1 - q.M.cl d ∈ q.M.special.gd.positive
    rw [add_sub_right_comm]
    exact PointedCone.add_mem_algInterior hd (h 1 zero_le_one)

end Plus

section
variable {G : Ground}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shape (.mk G I)}
  {J : Type} [Fintype J] [DecidableEq J] {T : Shape (.mk G J)}
  {a : Counter S σ} {b : Counter T τ}

/-- Ability to pull arbitrary widths along a tunnel's roof. -/
def Lets {k : Type} [CommRing k] {X Y : Space k} {A : GD X} {B : GD Y} (r : GD.Roof B A) : Prop :=
  ∃ g : EPicR A →ₗ[ℝ] EPicR B,
    ∀ x, EPicR.pull r.forget (g x) = EPicR.pull r.map x

variable [TunnelAPI G] {r : GD.Roof b.M.special.gd a.M.special.gd}
  {i : a.Map b}

omit [Finite τ] in
/-- Weakness transfer on arbitrary additional widths. -/
lemma weak_more (it : i.Tunnel r) (see : b.M.Sees)
    (A : (ρ → ℝ) →ₗ[ℝ] EPicR a.M.special.gd)
    (B : (ρ → ℝ) →ₗ[ℝ] EPicR b.M.special.gd)
    (hor : ∀ x, EPicR.pull r.forget (B x) = EPicR.pull r.map (A x))
    {x} (h : A x ∈ a.M.special.gd.weak) : B x ∈ b.M.special.gd.weak := by
  let a' : Counter S ρ := {a with L := A}
  let b' : Counter T ρ := {b with L := B}
  let j : a'.Map b' := ⟨.id,i.fee⟩
  have eid : ∀ x, j.wd x = x := fun _ => rx_id _
  have jt : j.Tunnel r := {
    it with
    nonneg := by intro x hx; rwa [eid]
    hor := by intro x; rw [eid]; exact hor x
  }
  have h' : a'.L x - a'.M.cl 0 ∈ a'.M.special.gd.weak := by
    rw [map_zero,sub_zero]; exact h
  have v := (jt.good see).weak h'
  rw [eid,map_zero,map_zero,sub_zero] at v
  exact v

/-- Extend an enlarged counter through a tunnel. -/
lemma continue_palette (it : i.Tunnel r)
    (lets : Lets r) (hb : b.Healthy) (see : b.M.Sees)
    (p : Plus a) (hp : p.full.Healthy) :
    ∃ u : Plus b, u.full.Healthy ∧
      ∃ j : p.full.Map u.full,
        j.Tunnel r ∧ j.Good ∧
        j.comp p.inc = u.inc.comp i ∧
        j.fee = i.fee ∧
        (i.Lit → j.Lit) := by
  obtain ⟨g,hg⟩ := lets
  let L' := g.comp p.L
  have hor : ∀ x, EPicR.pull r.forget (L' x) = EPicR.pull r.map (p.L x) :=
    fun _ => hg _
  let u := Plus.extra b L'
  refine ⟨u,Plus.healthy_extra L' hb
    (fun _ hx => weak_more it see p.L L' hor (hp.weak hx)),?_⟩
  obtain ⟨h,hh,pos,lit,add⟩ := splice p.split i.base (fun _ => it.nonneg)
  let j : p.full.Map u.full := ⟨h,i.fee⟩
  have jt : j.Tunnel r := {
    it with
    nonneg := pos _
    hor := by
      intro x
      change EPicR.pull r.forget (b.L (left (rx h x)) + L' (right (rx h x))) =
        EPicR.pull r.map (p.L x)
      obtain ⟨y,hy,e⟩ := add x
      change left (rx h x) = i.wd y at hy
      rw [hy,map_add,it.hor,hor,← map_add,← p.along y,← map_add,e]
  }
  refine ⟨j,jt,jt.good see,Counter.Map.ext hh rfl,rfl,?_⟩
  intro h
  exact fun _ => lit (fun _ hx => h hx) _

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Procession

/-!
# Single-step induction: a common testing model along a sequence

`forward`, `Lift.step`, `pass`. Suppose at each edge we buy a low
quote on the way to a high quote via a joint palette augmenting
the high one (on the same high model). Then we can keep a shared
palette improving along the sequence. At each edge:

* Every loss claim accumulated so far is preserved by passage to
  the next shared palette (`pass`, `meter_join`).
* Every comparison claim at that edge also holds on the next shared
  palette (`step`).
* The passage still uses the same roof and fee, now buying the whole
  shared quote there (one leg for all claims).

These rules are independent of what claims or sequence preceded or
will follow the step. Thus charges transport along sequences. We
state/prove this as an extension principle (no choice of representation
of words). Need the `Tunnel` etc hypotheses at each step.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Procession

open AG Lab Ordnance

variable {R : Roster} {S T U : Shape R}
    {A : Ordnance S} {B : Ordnance T} {C : Ordnance U}
    {σ τ ν : Type} [Finite σ] [Finite τ] [Finite ν]

/-- An augmented palette at a quote. -/
structure Rack (x : A.Quote σ) extends Plus x.q where
  healthy : toPlus.full.Healthy

namespace Rack

variable {x : A.Quote σ} (p : Rack x)

/-- The augmented quote itself. -/
def wide : A.Quote p.toPlus.w where
  q := p.toPlus.full
  healthy := p.healthy
  run := x.run

def leg : x.Leg p.wide Eq p.toPlus.e where
  map := p.toPlus.inc
  base := rfl
  good := p.toPlus.good
  lit := p.toPlus.lit
  run := by rintro _ _ _ _ rfl; intro; rfl

def thenAdd (s : Rack p.wide) : Rack x :=
  ⟨p.toPlus.thenAdd s.toPlus,s.healthy⟩

def source (x : A.Quote σ) : Rack x :=
  ⟨Plus.trivial x.q,x.healthy⟩

end Rack

variable {x : A.Quote σ} {y : B.Quote τ} {z : C.Quote ν}
    {r : A.Call → B.Call → Prop} {s : B.Call → C.Call → Prop}
    {f : Rate σ τ} {g : Rate τ ν}

def join (i : x.Leg y r f) (j : y.Leg z s g) :
    x.Leg z (fun a c => ∃ b, b.Available ∧ r a b ∧ s b c) (g.comp f) where
  map := j.map.comp i.map
  base := by change j.map.base.comp i.map.base = _; rw [i.base,j.base]
  good := j.good.comp i.good
  lit := j.lit.comp i.lit i.good
  run := by
    rintro a c ha hc ⟨b,hb,ab,bc⟩ d
    exact (j.run hb hc bc _).trans (i.run ha hb ab d)

private lemma meter_ext {q : Counter S σ} {a b : Meter q} (h : a.eval = b.eval) : a = b := by
  cases a; cases b; cases h; rfl

lemma meter_congr (i : x.Leg y r f)
    {r' : A.Call → B.Call → Prop} {f' : Rate σ τ}
    (i' : x.Leg y r' f') (e : i.map = i'.map) : i.meter = i'.meter := by
  cases i; cases i'; cases e; rfl

lemma meter_join (i : x.Leg y r f) (j : y.Leg z s g) (u) :
    (join i j).meter u = i.meter (j.meter u) := by
  refine meter_ext (funext fun t => ?_)
  change u.eval ((join i j).hom.script t) = u.eval (j.hom.script (i.hom.script t))
  rw [show (join i j).hom = j.hom.comp i.hom from
    j.good.deskHom_comp i.good _ _, Desk.Hom.script_comp]

lemma meter_thenAdd (p : Rack x) (q : Rack p.wide) (u) :
    (p.thenAdd q).leg.meter u = p.leg.meter (q.leg.meter u) :=
  (congrFun (meter_congr (p.thenAdd q).leg (join p.leg q.leg) rfl) u).trans
    (meter_join p.leg q.leg u)

/-- Carry any discrepancy along a leg. -/
lemma pass (i : x.Leg y r f) {m : Interval} {φ} (hφ : φ ∈ m.loss x.q) :
    (fun v => φ (i.meter v)) ∈ m.loss y.q := by
  let l : (Meter x.q → ℂ) →ₗ[ℂ] (Meter y.q → ℂ) :=
    ⟨⟨fun a => a ∘ i.meter,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  suffices m.loss x.q ≤ (m.loss y.q).comap l from this hφ
  rw [Interval.loss,Submodule.span_le]
  rintro _ ⟨a,b,ha,hb,e,rfl⟩
  apply Submodule.subset_span (R := ℂ)
  exact ⟨_,_,i.eligible ha,i.eligible hb,Interval.hears_hom e i.hom,rfl⟩

/-- Extension square. -/
structure Lift (p : Rack x) (i : x.Leg y r f) where
  post : Rack y
  width : Rate p.toPlus.w post.toPlus.w
  leg : p.wide.Leg post.wide r width
  comm : leg.map.comp p.leg.map = post.leg.map.comp i.map

lemma Lift.fee {p : Rack x} {i : x.Leg y r f} (l : Lift p i) :
    l.leg.map.fee = i.map.fee :=
  congrArg Counter.Map.fee l.comm

lemma Lift.meter {p : Rack x} {i : x.Leg y r f} (l : Lift p i) (u) :
    p.leg.meter (l.leg.meter u) = i.meter (l.post.leg.meter u) := by
  rw [← meter_join,← meter_join,meter_congr (join p.leg l.leg) (join i l.post.leg) l.comm]

lemma forward [Counter.TunnelAPI R.toGround] (p : Rack x) (i : x.Leg y r f)
    {h} (it : i.map.Tunnel h) (lets : Lets h) (see : y.q.M.Sees) :
    ∃ l : Lift p i, l.leg.map.Tunnel h := by
  obtain ⟨q,hq,j,jt,g,c,e,d⟩ := continue_palette it lets y.healthy see p.toPlus p.healthy
  let post : Rack y := ⟨q,hq⟩
  let leg : p.wide.Leg post.wide r j.base :=
    ⟨j,rfl,g,d i.lit,by
      intro a b ha hb ab t
      rw [e]
      exact i.run ha hb ab t⟩
  exact ⟨⟨post,_,leg,c⟩,jt⟩

/-- Price comparison along an edge via the joint palette.
Read with *one* meter on the latter. -/
def Compare (q : Rack y) {d : Rate σ q.toPlus.w} (i : x.Leg q.wide r d)
    (m : Interval) (a : Meter x.q → ℂ) (b : Meter y.q → ℂ) : Prop :=
  (fun u => a (i.meter u) - m.ratio * b (q.leg.meter u)) ∈ m.loss q.wide.q

namespace Lift

variable {p : Rack x} {q : Rack y} {d : Rate σ q.toPlus.w} {i : x.Leg q.wide r d}
    (l : Lift p i)

def nextRack : Rack y := q.thenAdd l.post

set_option backward.isDefEq.respectTransparency.types false in
lemma step {m a b} (h : Compare q i m a b) :
    (fun u => a (p.leg.meter (l.leg.meter u)) - m.ratio * b (l.nextRack.leg.meter u)) ∈
      m.loss l.nextRack.wide.q := by
  simp only [nextRack, meter, meter_thenAdd]
  exact pass l.post.leg h

end Lift

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Procession

/-!
# Carrying a wall measurement comparison

With joint palette as in the charge construction and actual
meridian legs this upgrades a price comparison to one
usable in a procession.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Procession

open AG Lab Ordnance Filter

lemma allows {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
    (r : G.Roof H) : Lets r := by
  have h : Function.Surjective (EPicR.pull r.forget) := by
    intro y
    change y ∈ (EPicR.pull r.forget).range
    induction y using RealCoeff.inductionOn with
    | add _ _ a b => exact add_mem a b
    | smul _ _ a => exact Submodule.smul_mem _ _ a
    | of' x =>
      induction x using EPic.inductionOn with
      | cls L =>
        obtain ⟨M,⟨e⟩⟩ := L.exists_desc r.forget (G.ff_restrict _) r.cover
        exact ⟨RealCoeff.of M.cls, by rw [EPicR.pull_of, EPic.pull_cls, ELine.cls_eq e]⟩
  obtain ⟨f,hf⟩ := Module.projective_lifting_property _ (EPicR.pull r.map) h
  exact ⟨f,DFunLike.congr_fun hf⟩

variable {R : Roster} {S T : Shape R}
    {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

lemma Rack.tunnel {x : A.Quote σ} (p : Rack x) :
    p.leg.map.Tunnel (.refl _) where
  zar _ _ := .of_forall fun _ => ⟨_,rfl⟩
  nonneg := p.leg.good.nonneg
  rational := id
  eff := id
  scalar := p.leg.good.scalar
  supp _ := rfl
  cl _ := rfl
  hor w := congrArg _ (p.toPlus.along w)

/-- Containing the palette as an orthant summand. -/
structure Rim (c : B.Edition ρ) (d : B.Edition τ) (g : Rate ρ τ) : Prop where
  incl : c.Into d g
  strip : Strip g

lemma Rim.refl (c : B.Edition ρ) : Rim c c LinearMap.id :=
  ⟨.refl c,.id⟩

lemma Rim.sum {c : B.Edition ρ} {d : B.Edition (ρ ⊕ τ)}
    (e : c.Into d head) : Rim c d head :=
  ⟨e,.head⟩

variable {b : A.ChartBook σ} {c : B.Edition ρ} {d : B.Edition τ}
    {f : Chord A σ B τ} {g : Rate ρ τ} (e : Rim c d g)
    {X : A.Rig} {Y : B.Rig}

/-- At the high chamber on Y with prices c, augment to the joint
prices d on the same rig. Its wide quote *is* the joint one. -/
def Rim.rack (y : c.chart.shelf.Active Y) (z : d.chart.shelf.Active Y) :
    Rack (c.chart.quote Y y) where
  w := τ
  L := d.price Y.cell
  e := g
  along := e.incl.eq y.ok z.ok
  split := e.strip
  healthy := z.healthy

def atRig {X : A.Rig} (s : b.Spot → ℂ) (x : b.shelf.Active X) : Meter (b.q X) → ℂ :=
  fun M => s ⟨X,x,M⟩

variable {w : Freight b d.chart f} {m : Interval}

/-- At every edge of the procession, turn the price bridge into
a loss claim. This is independent of which (good) edge we
choose, uniformly, in left-to-right order. Thus we can do finitely
many such comparisons on the same edge i before extending. -/
theorem Rim.ready {s : b.Spot → ℂ} {t : c.chart.Spot → ℂ}
    (h : w.Bridge (c := c.chart) g m s t) :
    ∀ᶠ X : A.Rig in atTop, ∀ᶠ Y : B.Rig in atTop,
      ∀ (x : b.shelf.Active X)
        (y : c.chart.shelf.Active Y) (z : d.chart.shelf.Active Y)
        (i : Freighter f x z), w.ships i →
        Compare (e.rack y z) i m (atRig s x) (atRig t y) := by
  filter_upwards [h s t rfl rfl] with X h
  filter_upwards [h] with Y h x y z i hi
  exact h i hi (e.rack y z).leg rfl

/-- After choosing this edge we can always extend it to the previous
palette, with the same tunnel and fee. Thus *all* the edge claims
and all previously accumulated claims transport (`Lift.step`,
`pass`). -/
theorem Rim.advance [Counter.TunnelAPI R.toGround] (a : B.Body)
    {x : b.shelf.Active X} (y : c.chart.shelf.Active Y)
    {z : d.chart.shelf.Active Y}
    (p : Rack (b.quote X x))
    (i : Freighter f x z) {r} (h : i.map.Tunnel r) :
    ∃ l : Lift (y := (e.rack y z).wide) p i, l.leg.map.Tunnel r :=
  forward p i h (allows _) (a.day Y.cell).sees

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Procession
