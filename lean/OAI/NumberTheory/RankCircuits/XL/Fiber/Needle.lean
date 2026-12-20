module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Motion
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Extend
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Jet
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Branch

/-!
# Local length cap

Fix a point and a base parameter t. A needle f is an integral shift of t
(e.g. t itself). Assume f vanishes at the point. We show:

* the points where it vanishes are deck conjugate;
* the length of the quotient of our local ring by (z,f) is at most
  the number of possible deck transformations fixing the point (as
  measured by any encoding which separates them at our level).

These are easy to assemble once we have the generic arguments on local
invariants and have determined the invariant subring on an affine chart.

Later, we will also have a lower bound from the behavior of modular functions;
these bounds will meet and give very strong consequences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

/-- A shifted base parameter. -/
structure Needle (q : Primes) (t f : X) : Prop where
  param : BaseParam q t
  form : ∃ c ∈ snow q, v q c ≤ 1 ∧ f = t - constX c

variable {A : Page q} {t f : X}

lemma BaseParam.needle (p : BaseParam q t) : Needle q t t :=
  ⟨p,0,zero_mem _,by simp⟩

variable [FiberAPI]

namespace Needle

variable (h : Needle q t f)
include h

lemma diff (A : Page q) : t - f ∈ A.O := by
  obtain ⟨_,a,b,rfl⟩ := h.form
  rw [sub_sub_cancel]
  exact A.snowO a b

lemma shine : Shine q f := by
  intro s
  obtain ⟨c,_,b,e⟩ := h.form
  rw [e]
  refine le_antisymm ?_ ((h.param.crisp s).lower c)
  mist only [h.param.one s,b,s.const c]

lemma ne : f ≠ 0 := h.shine.ne

lemma quiet : Quiet (deck (plinth q)) f := by
  obtain ⟨c,_,_,e⟩ := h.form
  rw [e]
  exact h.param.quiet.sub (fun _ g => Deck.const g _)

lemma affine (A : Page q) : f ∈ A.B t := by
  silk [A.t_B h.param,h.diff A,A.O_B t]

lemma field (A : Page q) : f ∈ A.F := A.B_le t (h.affine A)

/-- Deck invariant polynomials, expressed using f. -/
lemma invariant (A : Page q) : hush (deck (plinth q)) (A.B t) = adj A.O f := by
  apply le_antisymm
  · refine (A.invariant h.param).trans ?_
    exact (A.boxO.adj_le (A.boxO.box_adj f)).mpr
      ⟨le_adj ..,by silk [le_adj A.O f,A.boxO.mem_adj f,h.diff A]⟩
  · refine (A.boxO.adj_le (box_hush _ (A.boxB _))).mpr ⟨?_,
      mem_hush.mpr ⟨h.affine A,h.quiet⟩⟩
    intro g hg
    refine mem_hush.mpr ⟨A.O_B t hg,?_⟩
    obtain ⟨_,_,e⟩ := A.mem_C.mp (A.integers.le hg)
    rw [← e]
    exact fun _ b => Deck.const b _

variable {x y : A.Point} (m : f ∈ x.m)
include m

lemma chart : t ∈ x.R := by
  silk [h.diff A,x.kit]

lemma generates :
    x.m ⊓ hush (deck (plinth q)) (A.B t) ≤
      hush (deck (plinth q)) (A.B t) * (⌜A.z⌝ + ⌜f⌝) := by
  rw [h.invariant A]
  have o : x.m ⊓ A.O ≤ A.O * ⌜A.z⌝ := by
    intro g mg
    obtain ⟨n,a⟩ := Span.mem_inf.mp mg
    obtain ⟨_,c,rfl⟩ := A.mem_C.mp (A.integers.le a)
    exact A.integers.vanishes.mpr ⟨A.integers.le a,
      by rw [glow_const]; exact (x.const_small c).mp n⟩
  have b := (A.boxO.adj_le x.ring.box).mpr ⟨x.constants,x.ring.pocket.le m⟩
  have r := x.ring
  silk [adj_step A.O f,le_adj A.O f,
    Span.modular (show ⌜f⌝ * adj A.O f ≤ x.m by silk) A.O]

lemma conjugate (n : f ∈ y.m) :
    ∃ a ∈ deck (plinth q), Sends a x.R y.R := by
  have v := h.chart n
  refine (Page.Point.perch h.param (h.chart m)).conjugate
    (Page.Point.perch h.param v) ((h.generates m).trans ?_)
  rw [h.invariant A]
  have := (A.boxO.adj_le y.ring.box).mpr ⟨y.constants,y.ring.pocket.le n⟩
  silk [y.kit]

end Needle

namespace Page.Point

variable (x : A.Point)

/-- The stabilizer. -/
abbrev posts := stop (deck (plinth q)) x.R

lemma stiff_z (h : Shine q f) (k : f ∈ x.R) : Stiff x.R A.z f := by
  refine stiff x.cuts A.nz (x.ring.pocket.le x.z) k (fun w hw => ?_)
  rcases x.beam_cases hw with ⟨r,_,rfl⟩|⟨s,_,rfl⟩
  · exact .inl (r.z _)
  exact .inr (h s)

/-- Length upper bound for testing sharpness. -/
def Cap (x : A.Point) (m : ℕ) : Prop :=
  ∀ ⦃t f⦄, Needle q t f → f ∈ x.m → ∀ ⦃n⦄, Reach x.R A.z f n → n ≤ m

lemma cap_tab {u} (tab : Tab x.posts x.R u) :
    x.Cap u.card := by
  intro t f h k n r
  exact r.bound x.ring x.shut x.z k A.nz
    (x.stiff_z h.shine (x.ring.pocket.le k))
    stop_stays (fun _ g => Deck.const (stop_le g) _)
    ((perch h.param (h.chart k)).localize (h.generates k)) tab

/-- A code separates the KA residues. -/
lemma cap {ι : Type*} [Fintype ι] {m : ℕ}
    (card : Fintype.card ι ≤ m)
    (P : CX → ι → Prop) (total : ∀ ⦃a⦄, a ∈ x.posts → ∃ i, P a i)
    (sep : ∀ ⦃a⦄, a ∈ x.posts → ∀ ⦃b⦄, b ∈ x.posts →
      ∀ ⦃i⦄, P a i → P b i → KA.res A.M (wind a) = KA.res A.M (wind b)) :
    x.Cap m := by
  obtain ⟨_,tab⟩ := ((A.rollsF (plinth q)).mono (show x.posts ≤ _ from stop_le) x.le).tab
  intro _ _ h k _ r
  exact (x.cap_tab tab h k r).trans ((tab.bound P total
    (fun _ g _ h _ pa pb _ u => Deck.agree (stop_le g) (stop_le h)
      (sep g h pa pb) (A.level (x.le u)))).trans card)

/-- Elements in the stabilizer act trivially on the point residue. -/
lemma echo {a} (g : a ∈ x.posts) : Echo a x.R x.m := by
  obtain ⟨_,p,h⟩ := x.chart
  exact (perch p h).echo g


/-- Maximal ideal principal on the special fiber. -/
def Thin (x : A.Point) : Prop := Slender x.R x.m (x.R * ⌜A.z⌝)

lemma thin_of_power {k} (cap : x.Cap k) (p : Needle q t f) (m : f ∈ x.m)
    {y} (h : Shine q y) (u : y ∈ x.m)
    (d : f ∈ x.R * (⌜A.z⌝ + ⌜y ^ k⌝)) : x.Thin := by
  have one := cap p m (Reach.one x.ring x.z m)
  have sharp : ¬ Reach x.R A.z y 2 := by
    intro w
    have := cap p m ((w.pow x.ring.box
      (x.stiff_z h (x.ring.pocket.le u)) k).move d)
    omega
  have := Reach.sharp x.ring x.z u sharp
  exact ⟨_,u,by silk⟩

lemma thin_one (cap : x.Cap 1) : x.Thin := by
  obtain ⟨t,p,ht⟩ := x.chart
  obtain ⟨c,h,s,e⟩ := x.residue ht
  have n : Needle q t (t-constX c) := ⟨p,c,h,s,rfl⟩
  exact x.thin_of_power cap n e n.shine e (by silk [x.ring])

variable {x}

lemma Thin.gen (h : x.Thin) :
    ∃ y, x.m = x.R * (⌜A.z⌝ + ⌜y⌝) :=
  let ⟨y,_,_⟩ := h; ⟨y,by silk [x.kit]⟩

lemma Thin.move {y : A.Point} (h : x.Thin)
    {a} (g : a ∈ deck (plinth q)) (r : Sends a x.R y.R) : y.Thin := by
  obtain ⟨u,m,k⟩ := h
  refine ⟨_,r.m (Deck.in_harbor g) m,fun f hf => ?_⟩
  have := k ((Deck.inverse g r).m (Deck.in_harbor (inv_mem g)) hf)
  obtain ⟨_,b,_,c,e⟩ := Span.mem_add.mp this
  obtain ⟨_,b',rfl⟩ := mem_mul_atom.mp b
  obtain ⟨_,c',rfl⟩ := mem_mul_atom.mp c
  have za : a • A.z = A.z := Deck.const g _
  rw [← smul_inv_smul a f,← e,smul_add,smul_mul',smul_mul',za]
  silk [r b',r c']

lemma thin_extend {E : Page q} (h : A ≤ E) (m : A.M = E.M)
    {r} (t : (A.land r).Thin) : (E.land r).Thin := by
  obtain ⟨u,f,k⟩ := t
  refine ⟨_,mono_m h _ f,?_⟩
  silk [extend_m h m r,Terrace.z_mono h.2,(E.land r).kit,mono_land h r]

def Slit (x : A.Point) (i : A.Panel) :=
  Slender x.R x.m (x.R ⊓ (i.W * ⌜A.z⌝))

lemma Thin.slit (h : x.Thin) {i : A.Panel} (inc : x.R ≤ i.W) : x.Slit i := by
  obtain ⟨u,f,k⟩ := h
  exact ⟨_,f,by silk [x.kit]⟩

lemma slender_unique {I} (p : Pocket x.R I) (sl : Slender x.R x.m I)
    {s u} (i : x.On s) (j : x.On u)
    (v : ∀ f ∈ I, s.w f < 1) (w : ∀ f ∈ I, u.w f < 1) :
    A.panel s = A.panel u :=
  A.fabric.unique ((x.on_panel s).mp i) ((x.on_panel u).mp j) p sl
    (fun _ h => (A.tick s).vanishes.mpr ⟨x.le (p.le h),v _ h⟩)
    (fun _ h => (A.tick u).vanishes.mpr ⟨x.le (p.le h),w _ h⟩)

lemma Thin.unique (h : x.Thin) {s u} (i : x.On s) (j : x.On u) :
    A.panel s = A.panel u :=
  have k := (x.on_panel s).mp i
  have l := (x.on_panel u).mp j
  have p : Pocket x.R (x.R * ⌜A.z⌝) := by silk [x.kit]
  A.fabric.unique k l p h
    (show _ ≤ (A.panel s).W * ⌜A.z⌝ by silk)
    (show _ ≤ (A.panel u).W * ⌜A.z⌝ by silk)

end Page.Point
end OAI.NumberTheory.RankCircuits.XL.Fiber
