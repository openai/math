module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Syntax
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Finish
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Routes through syntax, recognizing balance, effacing

Suppose that generators tensor by coefficients, in particular neutral
spectators extend literally to cuts and any coefficient arrow costs
to leading order nothing. Construct the retagging operation on all terms.
It inherits the same estimates.

To prove balance it's enough to check on literal spectators with arbitrary
arrows, by the battery trick.

We also propagate effacement of generators to all terms.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open Filter Topology

variable {I : Type} {W H : Ac.{0}} [Abel H] {F : I → AF W H} {X Y Z T : W}


namespace Cut

instance : SemilatticeInf (Cut F X) where
  inf u v := ⟨fun i => u i ⊓ v i⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k i := le_inf (h i) (k i)

theorem pull_inf (u v : Cut F Y) (f : Mor X Y) :
    (u ⊓ v).pull f = u.pull f ⊓ v.pull f :=
  Cut.ext fun _ => Mor.pull_inf ..

theorem plus_def (u : Cut F X) (v : Cut F Y) :
    u.plus v = u.pull bip.fst ⊓ v.pull bip.snd :=
  rfl

theorem inf_eq (u v : Cut F X) :
    u ⊓ v = (u.plus v).pull (bip.lift (aid X) (aid X)) := by
  simp [plus_def,pull_inf,pull_pull]

theorem Near.inf {l : I → Length H ℝ} {a : Allow I} {f : Mor X Y}
    {u u' : Cut F X} {v v' : Cut F Y}
    (h : u.Near l a v f) (k : u'.Near l a v' f) :
    (u ⊓ u').Near l a (v ⊓ v') f := by
  rw [inf_eq,inf_eq]
  exact (h.map k).pull (by apply bip.ext_in <;> simp)

theorem pull_iso (u : Cut F Y) (e : IsoA X Y) : u.pull e.hom = u.push e.inv :=
  (u.push_iso e.symm).symm

theorem push_pull_iso (u : Cut F Z) {f : Mor X Y} {g : Mor Z T}
    (i : IsoA X Z) (j : IsoA Y T) (e : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    (u.pull i.hom).push f = (u.push g).pull j.hom := by
  rw [pull_iso,pull_iso,push_push,push_push]
  congr 1
  refine j.hom_isIso.cancel_right.mp ?_
  rw [Mor.seq_assoc,e,i.inv_hom_seq,Mor.seq_assoc,j.inv_hom,Mor.seq_aid]

theorem iso_along {u : Cut F X} {v : Cut F Y} {e : IsoA X Y}
    (h : u = v.pull e.hom) :
    u.Along v e.hom ∧ v.Along u e.inv := by
  subst u
  exact ⟨v.out _,along_push.mpr (v.pull_iso e).ge⟩

end Cut

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {N : Type}

/-- Literal spectator action. -/
structure Spectator (F : I → AF W H) (l : I → Length H ℝ) (b : N → A)
    (S : ActionA W A) where
  see (n) {X : W} : Cut F X → Cut F (S X (b n))
  size (n) {X : W} (u : Cut F X) (i) :
    Cut.size l (see n u) i = Cut.size l u i * len A (b n)
  pull (n) {X Y : W} (v : Cut F Y) (f : Mor X Y) :
    see n (v.pull f) = (see n v).pull (S.map f (aid _))
  push (n) {X Y : W} (u : Cut F X) (f : Mor X Y) :
    see n (u.push f) = (see n u).push (S.map f (aid _))
  inf (n) {X : W} (u v : Cut F X) :
    see n (u ⊓ v) = see n u ⊓ see n v

variable {l : I → Length H ℝ} {b : N → A} {S : ActionA W A}
    (s : Spectator F l b S)

theorem Spectator.cost (n : N) (u : Cut F X) (v : Cut F Y) (f : Mor X Y) (i) :
    Cut.cost l (s.see n u) (s.see n v) (S.map f (aid _)) i =
      Cut.cost l u v f i * len A (b n) := by
  change Cut.size l (s.see n u) i -
    Cut.size l (s.see n u ⊓ (s.see n v).pull (S.map f (aid _))) i = _
  rw [← s.pull,← s.inf,s.size,s.size, ← sub_mul]
  rfl


/-- Route the cut through coefficients. -/
structure Route (U : Filter I) (u : Cut F X) (t : ∀ a, Cut F (S X a)) : Prop where
  unit : t (tUnit A) = u.pull (S.unit X).hom
  see (n) : t (b n) = s.see n u
  assoc (a n) :
    s.see n (t a) = (t (a ⊗ₒ b n)).pull (S.assoc X a (b n)).hom
  pole {a c} (g : Mor a c) : (t a).Near l (.vanishing U) (t c) (S.map (aid X) g)

variable {s} {U : Filter I}

namespace Route
variable {u : Cut F X} {t : ∀ a, Cut F (S X a)}

theorem mono (h : Route s U u t) {U' : Filter I} (hw : U' ≤ U) : Route s U' u t :=
  { h with pole := fun g =>
      (show Tendsto _ U (𝓝 (0 : ℝ)) from h.pole g).mono_left hw }

theorem inf {v : Cut F X} {t' : ∀ a, Cut F (S X a)}
    (h : Route s U u t) (k : Route s U v t') :
    Route s U (u ⊓ v) (fun a => t a ⊓ t' a) where
  unit := by rw [h.unit,k.unit,Cut.pull_inf]
  see n := by rw [h.see,k.see,s.inf]
  assoc a n := by rw [s.inf,h.assoc,k.assoc,Cut.pull_inf]
  pole g := (h.pole g).inf (k.pole g)

theorem pull (h : Route s U u t) (f : Mor Y X) :
    Route s U (u.pull f) (fun a => (t a).pull (S.map f (aid a))) where
  unit := by rw [h.unit,Cut.pull_pull,Cut.pull_pull,S.unit_nat]
  see n := by rw [h.see,s.pull]
  assoc a n := by
    rw [s.pull,h.assoc,Cut.pull_pull,Cut.pull_pull,S.assoc_nat]; simp
  pole g := (h.pole g).pull (by simp [← S.map_seq])

theorem push (h : Route s U u t) (f : Mor X Y) :
    Route s U (u.push f) (fun a => (t a).push (S.map f (aid a))) where
  unit := by
    rw [h.unit]
    exact Cut.push_pull_iso _ _ _ (S.unit_nat f)
  see n := by rw [h.see,s.push]
  assoc a n := by
    rw [s.push,h.assoc]
    apply Cut.push_pull_iso
    rw [S.assoc_nat]; simp
  pole g := (h.pole g).push (by simp [← S.map_seq])

end Route


/-- If every object has a route given by the panel action. -/
theorem Panel.network (p : Panel F)
    (h : ∀ X, Route s U (p.on X) (fun a => p.on (S X a))) :
    p.Network l U b S where
  pole X _ _ g := (h X).pole g
  unit X := Cut.iso_along (h X).unit
  assoc X a n := Cut.iso_along ((h (S X a)).see n |>.trans ((h X).assoc a n))
  cost {X Y} f n i := by
    rw [p.fault_eq,(h X).see,(h Y).see]
    exact s.cost _ _ _ _ _
  size X n i := by
    change Cut.size _ (p.on _) _ = _
    rw [(h X).see]
    exact s.size _ _ _

namespace Palette
variable (p : Palette F) (s U)

/-- Routes of generators. -/
def Driven : Prop :=
  ∀ {X} (u : Cut F X), p.basic u →
    ∃ t, Route s U u t ∧ ∀ a, p.Term (t a)

namespace Driven
variable {p s U} (h : p.Driven s U)
include h

theorem route {u : Cut F X} (hu : p.Term u) :
    ∃ t, Route s U u t ∧ ∀ a, p.Term (t a) := by
  induction hu using Palette.induction with
  | gen u hu => exact h u hu
  | @plus X Y u v _ _ ih ik =>
    obtain ⟨t,r,k⟩ := ih
    obtain ⟨t',r',k'⟩ := ik
    rw [Cut.plus_def]
    refine ⟨_,(r.pull bip.fst).inf (r'.pull bip.snd),fun a => ?_⟩
    let e := (S.right a).bipIso X Y
    have w := ((k a).plus (k' a)).pull (f := e.hom) ⟨_,e.hom_inv⟩
    rw [Cut.plus_def,Cut.pull_inf,Cut.pull_pull,Cut.pull_pull] at w
    simp only [e,AF.bipIso_hom_fst,AF.bipIso_hom_snd] at w
    exact w
  | pull u _ f hf ih =>
    obtain ⟨t,r,k⟩ := ih
    exact ⟨_,r.pull f,fun a => (k a).pull (split_map hf (S.right a))⟩
  | push u _ f hf ih =>
    obtain ⟨t,r,k⟩ := ih
    exact ⟨_,r.push f,fun a => (k a).push (hf.map (S.right a))⟩

@[instance_reducible]
def action : ActionA p.cat A :=
  p.tags.action S fun X a => ⟨_,(h.route (p.term X)).choose_spec.2 a⟩

theorem coherent (hs : S.Coherent) : h.action.Coherent :=
  p.tags.coherent hs _

theorem follows (X : p.cat) :
    Route s U (p.label X) (fun a => p.label (h.action X a)) :=
  (h.route (p.term X)).choose_spec.1


theorem network : p.panel.Network l U b h.action where
  pole X _ _ g := (h.follows X).pole g
  unit X := Cut.iso_along (h.follows X).unit
  assoc X a n :=
    Cut.iso_along (((h.follows (h.action X a)).see n).trans ((h.follows X).assoc a n))
  cost {X Y} f n i := by
    change Cut.cost l (p.label (h.action X (b n))) (p.label (h.action Y (b n)))
      (S.map (p.wire.map f) (aid (b n))) i = _
    erw [(h.follows X).see,(h.follows Y).see]
    exact s.cost _ _ _ _ _
  size X n i := by
    change Cut.size l (p.label (h.action X (b n))) i = _
    erw [(h.follows X).see]
    exact s.size _ _ _

end Driven
end Palette

section Wide
variable {P : WideA W} (hs : Stable P S)

@[instance_reducible]
def Cut.wide {X : P.cat} (u : Cut F (P.incl X)) : Cut (fun i => P.incl.seq (F i)) X :=
  ⟨u.atIndex⟩

@[instance_reducible]
def Cut.wire {X : P.cat} (u : Cut (fun i => P.incl.seq (F i)) X) : Cut F (P.incl X) :=
  ⟨u.atIndex⟩

@[instance_reducible]
def Spectator.wide (s : Spectator F l b S) (hs : Stable P S) :
    Spectator (fun i => P.incl.seq (F i)) l b hs.action where
  see n _ u := (s.see n u.wire).wide
  size n _ u := s.size n u.wire
  pull n _ _ v f := congrArg Cut.wide (s.pull n v.wire (P.incl.map f))
  push n _ _ u f := congrArg Cut.wide (s.push n u.wire (P.incl.map f))
  inf n _ u v := congrArg Cut.wide (s.inf n u.wire v.wire)

theorem Route.wide {X : P.cat} {u : Cut F (P.incl X)} {t}
    (h : Route s U u t) :
    Route (s.wide hs) U (u.wide (X := X)) (fun a => (t a).wide) where
  unit := congrArg Cut.wide h.unit
  see n := congrArg Cut.wide (h.see n)
  assoc a n := congrArg Cut.wide (h.assoc a n)
  pole g := h.pole g

def Panel.wide (p : Panel F) (P : WideA W) :
    Panel (fun i => P.incl.seq (F i)) where
  cut i X := p.cut i (P.incl X)
  fst i X Y := p.fst i (P.incl X) (P.incl Y)
  snd i X Y := p.snd i (P.incl X) (P.incl Y)
  inl i X Y := p.inl i (P.incl X) (P.incl Y)
  inr i X Y := p.inr i (P.incl X) (P.incl Y)

end Wide
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open Law

variable {A C D : Ac.{0}} [Tensor A] {N : Type}


section Pair

variable [Abel A] [Measured A] [TensorMeasured A]

theorem Batteries.two {b : N → A} (hb : Batteries b)
    (hm : ∀ n m, ∃ u, Nonempty (IsoA (b n ⊗ₒ b m) (b u))) (x y : A) :
    ∃ (n p q : N), len A (b n) = 1 ∧
      Nonempty (IsoA (x ⊗ₒ b n) (b p)) ∧ Nonempty (IsoA (y ⊗ₒ b n) (b q)) := by
  obtain ⟨m,p,e,h,_⟩ := hb x
  obtain ⟨s,q,k,h',_⟩ := hb (y ⊗ₒ b m)
  obtain ⟨n,⟨t⟩⟩ := hm m s
  obtain ⟨u,⟨v⟩⟩ := hm p s
  let a (x : A) := ((tLeft x).iso t.symm).trans (tAssoc x (b m) (b s)).symm
  refine ⟨n,u,q,?_,⟨((a x).trans ((tRight _).iso e)).trans v⟩,⟨(a y).trans k⟩⟩
  rw [← (len A).iso t,len_tObj,h,h',one_mul]

end Pair

namespace View

open CategoryTheory.Langlands

variable {ι : Type} [Fintype ι]

-- As in Law.Pair.
private theorem sq_sum {X Y X' Y' : C} {f : ι → Mor X Y} {g : ι → Mor X' Y'}
    {s : Mor X X'} {t : Mor Y Y'} (h : ∀ i, f i ≫ₐ t = s ≫ₐ g i) :
    (∑ i, f i) ≫ₐ t = s ≫ₐ ∑ i, g i := by
  change t.postHom (∑ i, f i) = s.preHom (∑ i, g i)
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i

private theorem pair_amp {r : ∀ {X Y : C}, Mor X Y → ℝ} (hr : RespectsSplit r)
    (S : ActionA C A) (n : A) (h : ∀ {X Y} (f : Mor X Y), r ((S.right n).map f) = r f)
    (p : Fmt C ι) (q : Fmt A ι) {q'} (e : (q.map (tRight n)).Iso q') :
    r (Fmt.pair S p q) = r (Fmt.pair S p q') := by
  rw [← h,Fmt.map_pair]
  refine Eq.trans ?_ (hr.sq _ _ (Fmt.pair_iso S.toBiAF (.refl p) e))
  exact hr.sq (S.assoc _ _ _) (S.assoc _ _ _) (sq_sum fun i =>
    S.assoc_nat (p.arr i) (q.arr i) (aid n))

variable [Abel D] [Measured D] [Abel A] [Measured A] [TensorMeasured A]
    {b : N → A}

theorem compare (hb : Batteries b)
    (hm : ∀ n m, ∃ u, Nonempty (IsoA (b n ⊗ₒ b m) (b u)))
    (S : ActionA C A) (T : ActionA D A)
    (hr : ∀ a, ∀ {X Y} (f : Mor X Y),
      (len D).rk ((T.right a).map f) = len A a * (len D).rk f)
    (V : AF C D)
    (v : ∀ X n, IsoA (T (V X) (b n)) (V (S X (b n))))
    (hnat : ∀ {X Y n m} (f : Mor X Y) (g : Mor (b n) (b m)),
      T.map (V.map f) g ≫ₐ (v Y m).hom = (v X n).hom ≫ₐ V.map (S.map f g))
    (p : Fmt C ι) (q : Fmt A ι) :
    (len D).rk (Fmt.pair T (p.map V) q) =
      (len D).rk (V.map (Fmt.pair S p q)) := by
  obtain ⟨n,k,m,hn,⟨a⟩,⟨c⟩⟩ := hb.two hm q.src q.tgt
  have t {X Y} (f : Mor X Y) : (len D).rk ((T.right (b n)).map f) = (len D).rk f := by
    rw [hr (b n),hn,one_mul]
  have s {X Y} (f : Mor X Y) :
      (len D).rk (V.map ((S.right (b n)).map f)) = (len D).rk (V.map f) :=
    ((len D).respectsSplit.sq _ _ (hnat (n := n) (m := n) f (aid _))).symm.trans (t _)
  let q' : Fmt A ι :=
    ⟨b k,b m,fun i => a.inv ≫ₐ (tRight (b n)).map (q.arr i) ≫ₐ c.hom⟩
  let e : (q.map (tRight (b n))).Iso q' :=
    ⟨a,c,fun i => (a.hom_inv_seq _).symm⟩
  refine (pair_amp (len D).respectsSplit T _ t _ q e).trans
    (Eq.trans ?_ (pair_amp ((len D).respectsSplit.map V) S _ s _ q e).symm)
  rw [Fmt.map_pair]
  exact (len D).respectsSplit.sq (v p.src k) (v p.tgt m)
    (sq_sum fun i => hnat (p.arr i) (q'.arr i))


/-- Balance from a restricted natural isomorphism. -/
theorem balanced [Tensor D] [TensorMeasured D] (hb : Batteries b)
    (hm : ∀ n m, ∃ u, Nonempty (IsoA (b n ⊗ₒ b m) (b u)))
    (S : ActionA C A) {j : TFun A D} (hj : ∀ a, len D (j a) = len A a)
    (V : AF C D)
    (v : ∀ X n, IsoA (V X ⊗ₒ j (b n)) (V (S X (b n))))
    (hnat : ∀ {X Y n m} (f : Mor X Y) (g : Mor (b n) (b m)),
      (V.map f ⊗ₐ j.map g) ≫ₐ (v Y m).hom = (v X n).hom ≫ₐ V.map (S.map f g)) :
    IsBalanced S (observe V j) := by
  intro q
  rw [observe_rk]
  let T := (ActionA.regular D).restrict j
  refine compare hb hm S T ?_ V v hnat q.left q.right
  intro a _ _ f
  change (len D).rk (f ⊗ₐ j.map (aid a)) = _
  rw [j.map_aid, ← hj]
  exact (tRight_scales (j a)).rk_mul f
end View

namespace Panel.Station

variable {I : Type} {H : Ac.{0}} [Abel H] {F : I → AF C H}
  {p : Panel F} {l : I → Length H ℝ} {U : UFrame I}
  [Abel A] [Measured A] [TensorMeasured A]
  [Abel D] [Measured D] [Tensor D] [TensorMeasured D]
  {S : ActionA C A} {b : N → A} {j : TFun A D}
  {V : AF p.exact.cat D} (hv : Station l U V)
  (h : p.Closed) (s : p.Scale l U S)

local notation "P" => p.exact
local notation "J" => p.fine l U
local notation "box" X:max n:max => p.exact.of (S (p.exact.incl X) (b n))

/-- Recognition conditions on the exact category. For coefficient arrows,
it's enough to check on a roof with observed-epic denominator. -/
theorem recognize (hb : Batteries b)
    (hm : ∀ n m, ∃ u, Nonempty (IsoA (b n ⊗ₒ b m) (b u)))
    (hj : ∀ a, len D (j a) = len A a)
    (v : ∀ X n, IsoA (V X ⊗ₒ j (b n)) (V (box X n)))
    (slot : ∀ {X Y} (f : Mor X Y) n, ∃ k : Mor (box X n) (box Y n),
        (P).incl.map k = S.map ((P).incl.map f) (aid (b n)) ∧
        V.map k ≫ₐ (v Y n).inv = (v X n).inv ≫ₐ (V.map f ⊗ₐ aid _))
    (coeff : ∀ (X) {n m} (g : Mor (b n) (b m)),
      ∃ (Z : (P).cat) (f : Mor Z (box X n)) (k : Mor Z (box X m))
        (G : D) (q : Mor G (V Z)),
        (P).incl.map f ≫ₐ S.map (aid _) g = (P).incl.map k ∧ (q ≫ₐ V.map f).Epic ∧
        q ≫ₐ V.map k ≫ₐ (v X m).inv =
          q ≫ₐ V.map f ≫ₐ (v X n).inv ≫ₐ (aid _ ⊗ₐ j.map g)) :
    IsBalanced s.fine.action (observe (hv.obs h) j) := by
  let T := s.fine.action
  let W := hv.obs h
  let π := (first l U h).forward
  let w (X : (J).cat) n : IsoA (W X ⊗ₒ j (b n)) (W (T X (b n))) :=
    v ((P).of ((J).incl X)) n
  have left {X Y : (J).cat} (f : Mor X Y) (n) :
      W.map (T.map f (aid (b n))) ≫ₐ (w Y n).inv =
        (w X n).inv ≫ₐ (W.map f ⊗ₐ aid _) := by
    refine (first l U h).natural (F := (T.right (b n)).seq W)
      (G := W.seq (tRight (j (b n)))) (fun X => (w X n).inv) ?_ f
    intro X Y f
    obtain ⟨k,e,t⟩ := slot f n
    have e' : T.map (π.map f) (aid (b n)) = π.map k := (J).faithful e.symm
    change (hv.obs h).map (T.map (π.map f) _) ≫ₐ _ =
      _ ≫ₐ ((hv.obs h).map (π.map f) ⊗ₐ _)
    erw [e',hv.obs_map,hv.obs_map]
    exact t
  have right (X : (J).cat) {n m} (g : Mor (b n) (b m)) :
      W.map (T.map (aid X) g) ≫ₐ (w X m).inv =
        (w X n).inv ≫ₐ (aid _ ⊗ₐ j.map g) := by
    obtain ⟨Z,f,k,G,q,e,hf,t⟩ := coeff ((P).of ((J).incl X)) g
    have e' : π.map f ≫ₐ T.map (aid X) g = π.map k := (J).faithful e
    have u : W.map (π.map f) = V.map f := hv.obs_map h f
    have u' : W.map (π.map k) = V.map k := hv.obs_map h k
    refine hf.cancel.mp ?_
    erw [Mor.seq_assoc q, Mor.seq_assoc q, ← u,← Mor.seq_assoc (W.map _),← W.map_seq,e',u,u']
    exact t
  refine View.balanced hb hm T hj W w ?_
  intro X Y n m f g
  have t : W.map (T.map f g) ≫ₐ (w Y m).inv =
      (w X n).inv ≫ₐ (W.map f ⊗ₐ j.map g) := by
    rw [← Mor.seq_aid f, ← Mor.aid_seq g,T.map_seq,W.map_seq,
      Mor.seq_assoc,right,← Mor.seq_assoc,left,Mor.seq_assoc,← tMap_seq]
    simp
  refine (w Y m).inv_isIso.cancel_right.mp ?_
  simp [t]
end Panel.Station

namespace Palette

variable {I : Type} {H : Ac.{0}} [Abel H] {F : I → AF C H}
  {p : Palette F} {X Y Z : C}

@[instance_reducible]
def atTerm {u : Cut F X} (h : p.Term u) : p.panel.exact.cat :=
  p.panel.exact.of (p.of h)

def arena : AF p.panel.exact.cat C := p.panel.exact.incl.seq p.wire

theorem arena_faithful : (arena (p := p)).Faithful :=
  fun _ _ _ _ h => p.panel.exact.faithful h

def arrow {u : Cut F X} {v : Cut F Y} (hu : p.Term u) (hv : p.Term v)
    {f : Mor X Y} (h : u.Along v f) : Mor (atTerm hu) (atTerm hv) :=
  p.panel.exact.arrow (f := p.tags.arrow f) h

def narrow {u u' : Cut F X} (hu' : p.Term u') (hu : p.Term u) (h : u' ≤ u) :
    Mor (atTerm hu') (atTerm hu) :=
  arrow hu' hu (Cut.along_aid.mpr h)

/-- A term has a subterm whose inclusion vanishes after observation. -/
def Effaced (V : AF p.panel.exact.cat D) {u : Cut F X} (hu : p.Term u) : Prop :=
  ∃ u', ∃ (hu' : p.Term u') (h : u' ≤ u), V.map (narrow hu' hu h) = 0

theorem effaced [Abel D] (V : AF p.panel.exact.cat D)
    (mono : ∀ {X Y} (f : Mor X Y), p.panel.Mono (p.panel.exact.incl.map f) →
      (V.map f).Monic)
    (epi : ∀ {X Y} (f : Mor X Y), p.panel.TracksPush (p.panel.exact.incl.map f) →
      (V.map f).Epic)
    (gen : ∀ {X} (u : Cut F X) (h : p.basic u), Effaced V (Term.gen h))
    {u : Cut F X} (hu : p.Term u) :
    Effaced V hu := by
  induction hu using Palette.induction with
  | gen u h => exact gen u h
  | plus u v hu hv ih ik =>
    obtain ⟨u',hu',h,t⟩ := ih
    obtain ⟨v',hv',k,r⟩ := ik
    refine ⟨_,hu'.plus hv',Cut.plus_mono h k,?_⟩
    have e : narrow (hu'.plus hv') (hu.plus hv) (Cut.plus_mono h k) =
        bip.map (narrow hu' hu h) (narrow hv' hv k) :=
      arena_faithful (bip.map_aid _ _).symm
    rw [e]
    change V.map (bip.map (narrow hu' hu h) (narrow hv' hv k)) = 0
    rw [bip.map_eq_desc]
    simp [bip.desc,t,r]
  | pull u hu f hf ih =>
    obtain ⟨u',hu',h,t⟩ := ih
    refine ⟨_,hu'.pull hf,Cut.pull_mono h _,?_⟩
    have e :
        narrow (hu'.pull hf) (hu.pull hf) (Cut.pull_mono h _) ≫ₐ arrow _ hu (u.out f) =
          arrow (hu'.pull hf) hu' (u'.out f) ≫ₐ narrow hu' hu h :=
      arena_faithful ((Mor.aid_seq f).trans (Mor.seq_aid f).symm)
    obtain ⟨r,hr⟩ := hf
    let g := arrow (hu.pull ⟨r,hr⟩) hu (u.out f)
    have m := mono g ⟨fun _ => rfl, p.tags.arrow r, hr⟩
    apply m.cancel.mp
    rw [← V.map_seq,e,V.map_seq,t,Mor.seq_zero,Mor.zero_seq]
  | push u hu f hf ih =>
    obtain ⟨u',hu',h,t⟩ := ih
    refine ⟨_,hu'.push hf,Cut.push_mono h _,?_⟩
    have e :
        arrow hu' (hu'.push hf) (u'.into f) ≫ₐ
          narrow _ (hu.push hf) (Cut.push_mono h _) =
          narrow hu' hu h ≫ₐ arrow hu (hu.push hf) (u.into f) :=
      arena_faithful ((Mor.seq_aid f).trans (Mor.aid_seq f).symm)
    have m := epi (arrow hu' (hu'.push hf) (u'.into f)) (fun _ => rfl)
    apply m.cancel.mp
    rw [← V.map_seq,e,V.map_seq,t,Mor.zero_seq,Mor.seq_zero]


theorem efface (V : AF p.panel.exact.cat D)
    (all : ∀ {X} {u : Cut F X} (hu : p.Term u), Effaced V hu)
    (Y : p.panel.exact.cat) :
    ∃ (X : _) (f : Mor X Y), (p.panel.exact.incl.map f).IsIso ∧ V.map f = 0 := by
  obtain ⟨u,hu,h,t⟩ := all (p.term (p.panel.exact.incl Y))
  refine ⟨_,narrow hu (p.term _) h,?_,t⟩
  exact ⟨p.tags.arrow (aid _),Mor.aid_seq (aid (arena.obj Y)),
    Mor.aid_seq (aid (arena.obj Y))⟩

end Palette
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
