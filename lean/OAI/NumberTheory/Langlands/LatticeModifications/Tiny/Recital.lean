module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Outlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Paired-arrow criterion for comparing enhanced probe fares

The criterion allows completely independent representatives per
pad arrow. The low-level input is the Scores machinery (and scaling
of lengths); nothing else about how the arrows were made is used.

Supplementary probe: get paired steps through the score.

Primary probe: given low-loss vertices at all high points, conclude
fare convergence on every complex of seeds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Rees DG _root_.CategoryTheory Filter Topology
open scoped Ac

set_option autoImplicit false

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
    {ι : Type} {d : ι → ℕ} {H : Heart}
    {u : S → Probe.Line ℚ d → Prop}

variable {J K : Heart}
  {T V : Type} {l : Filter T} {scale : T → ℝ}
  {x : T → V → J.C} {y : T → V → K.C}
  {pure : V → Prop}

structure Chord (J K H : Heart) {T V : Type}
    (x : T → V → J.C) (y : T → V → K.C) (pure : V → Prop) where
  left (t : T) : AF J.C H.C
  right (t : T) : AF K.C H.C
  plays (t : T) {i j} :
    Mor (left t (x t i)) (left t (x t j)) →
    Mor (right t (y t i)) (right t (y t j)) → Prop
  start (t : T) (i) (_ : pure i) :
    Mor (left t (x t i)) (right t (y t i))

abbrev Chord.score (c : Chord J K H x y pure) (l : Filter T) :
    Scores H.C T V where
  X t i := c.left t (x t i)
  Y t i := c.right t (y t i)
  l := l
  pure := pure
  plays := c.plays
  start := c.start

structure Chord.Good (c : Chord J K H x y pure) (l : Filter T)
    (scale : T → ℝ) : Prop where
  score : (c.score l).Good
  pos (t) : 0 < scale t
  left (t) : (c.left t).Scales 1
  right (t) : (c.right t).Scales (scale t)

def Recital (post : Pad u → V) (c : Chord J K H x y pure)
    (A : Mint J) (B : Mint K) (X : Show S A.metal d) (t : T)
    (Y : Show S B.metal d) : Prop :=
  ∃ (i : ∀ p, (stalls u X).obj p ≅ A.up.obj (x t (post p)))
    (j : ∀ p, (stalls u Y).obj p ≅ B.up.obj (y t (post p))),
    ∀ {p q} (f : p ⟶ q), ∃ g h,
      (stalls u X).map f ≫ (i q).hom = (i p).hom ≫ A.up.map g ∧
      (stalls u Y).map f ≫ (j q).hom = (j p).hom ≫ B.up.map h ∧
      c.plays t ((c.left t).map g) ((c.right t).map h)

variable {post : Pad u → V}
  {c : Chord J K H x y pure}
  {A : Mint J} {B : Mint K} {N : Mint H}

-- Faster unification of enhanced pack and vertex components
set_option backward.isDefEq.lazyProjDelta false

-- Argument of Afterimage, avoiding its larger imports.
private theorem faithful (a : A.Good 1) : A.up.Faithful where
  map_injective e := by
    have h : A.lift.Faithful := by
      refine a.exact.faithful_iff.mpr fun X hz => len_faithful J.C X ?_
      have z : A.metal.price.mass (A.lift X).1 = 0 :=
        A.metal.price.mass_of_isZero ((Limits.IsZero.iff_id_eq_zero _).mpr hz)
      rwa [a.mass,one_mul] at z
    exact h (Mor.unheart_inj e)

private theorem scripted {q : Pad u → J.C} {X : Show S A.metal d}
    (a : A.Good 1)
    (i : ∀ p, (stalls u X).obj p ≅ A.up.obj (q p))
    (g : ∀ {p r : Pad u}, (p ⟶ r) → (q p ⟶ q r))
    (h : ∀ {p r} (f : p ⟶ r),
      (stalls u X).map f ≫ (i r).hom = (i p).hom ≫ A.up.map (g f)) :
    ∃ s : Act q, Printed A s.text X ∧ ∀ {p r} (f : p ⟶ r), s.act f = g f := by
  have := faithful a
  let s : Act q := {
    act := g
    ident p := by
      change g (𝟙 p) = 𝟙 _
      apply A.up.map_injective
      rw [← cancel_epi (i p).hom, ← h, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id]
    run {p r z} f f' := by
      change g (f ≫ f') = g f ≫ g f'
      apply A.up.map_injective
      rw [← cancel_epi (i p).hom, ← h, Functor.map_comp, Functor.map_comp, Category.assoc,
        h, ← Category.assoc, h, Category.assoc]
  }
  exact ⟨s,⟨NatIso.ofComponents i h⟩,fun _ => rfl⟩

lemma Printed.bi {s : Pad u ⥤ J.C} {X}
    (h : Printed A s X) (a : A.Good 1) : Pad.Bi s := by
  have p : (seating u).Possible (s ⋙ A.up) := ⟨X,h⟩
  have := faithful a
  constructor
  · intro e
    have : ((Pad.row u e ⋙ s) ⋙ A.up).Additive := p.bi.row e
    exact Functor.additive_of_comp_faithful _ A.up
  · intro v
    have : ((Pad.col u v ⋙ s) ⋙ A.up).Additive := p.bi.col v
    exact Functor.additive_of_comp_faithful _ A.up

abbrev Act.send {q : Pad u → J.C} (s : Act q) (F : AF J.C H.C) :
    Act (fun p => F (q p)) where
  act f := F.map (s.act f)
  ident p := by rw [s.ident,F.map_aid]
  run f g := by rw [s.run,F.map_seq]

variable [MoritaLaw] [Probe.PricingAPI] [Probe.ComparisonAPI] [MintLaw] [Fintype ι]

variable (gc : c.Good l scale)
  (v : (seating u).Valid)
  (a : A.Good 1) (b : B.Good 1) (n : N.Good 1)

include v a n in
private theorem receive {q : Pad u → J.C} (s : Act q) {X} (p : Printed A s.text X)
    {F : AF J.C H.C} {k} (g : F.Scales k) (h : 0 < k) :
    ∃ Z, Printed N (s.send F).text Z ∧ ∀ z, z ∈ Probe.upper → ∀ r,
      tuition n.metal Z z r = k • tuition a.metal X z r := by
  have fg := n.pull g h
  rw [mul_one] at fg
  exact p.reprint v (p.bi a) a fg

variable {X : Show S A.metal d} {Y : T → Show S B.metal d}
  (r : ∀ t, Recital post c A B X t (Y t))

include gc v a b r

private theorem stage (n : N.Good 1) :
    ∃ w : Twins (c.score l) post, ∀ t, ∃ X' Y' : Show S N.metal d,
      Printed N (w.west t).text X' ∧ Printed N (w.east t).text Y' ∧
      ∀ z, z ∈ Probe.upper → ∀ e,
        tuition n.metal X' z e = tuition a.metal X z e ∧
        tuition n.metal Y' z e = scale t • tuition b.metal (Y t) z e := by
  choose i j hij using r
  choose f g hf hg play using fun t {p q : Pad u} (k : p ⟶ q) => hij t k
  choose s hs sf using fun t => scripted a (i t) (@f t) (@hf t)
  choose u' hu ug using fun t => scripted b (j t) (@g t) (@hg t)
  let w : Twins (c.score l) post := {
    west t := (s t).send (c.left t)
    east t := (u' t).send (c.right t)
    play t {_ _} k := by
      dsimp [Act.send]; rw [sf,ug]; exact play t k
  }
  refine ⟨w, fun t => ?_⟩
  obtain ⟨_,p,m⟩ := receive v a n (s t) (hs t) (gc.left t) one_pos
  obtain ⟨_,p',m'⟩ := receive v b n (u' t) (hu t) (gc.right t) (gc.pos t)
  simp only [one_smul] at m
  exact ⟨_,_,p,p',fun z h e => ⟨m z h e,m' z h e⟩⟩

theorem echoing :
    ∃ w : Twins (c.score l) post, w.Echo := by
  have m := H.master.toGood
  obtain ⟨w,p⟩ := stage gc v a b r m
  refine ⟨w, fun t => ?_⟩
  obtain ⟨_,_,px,py,_⟩ := p t
  exact ⟨px.responds (faithful m) (px.bi m),py.responds (faithful m) (py.bi m)⟩

theorem chorus [Probe.FundingAPI]
    (hh : (Probe.spec ℚ d).curtain.High (probeHigh d))
    (h : ∀ e, ∀ᶠ p in probeHigh d,
      ∃ ok, (c.score l).LowLoss (post ⟨e,p,ok⟩))
    {z} (hz : z ∈ Probe.upper) (e) :
    Tendsto (fun t => scale t • tuition b.metal (Y t) z e) l
      (𝓝 (tuition a.metal X z e)) := by
  have m := H.master.toGood
  obtain ⟨w,p⟩ := stage gc v a b r m
  choose X' Y' px py val using p
  let qa := fun r p => ∃ ok, (c.score l).LowLoss (post ⟨r,p,ok⟩)
  let I : Pad qa ⥤ Pad u := Pad.mkFunctor u (Pad.fst qa) (Pad.snd qa) (fun p => p.ok.choose)
  have ll (p : Pad qa) : (c.score l).LowLoss (post (I.obj p)) := p.ok.choose_spec
  let arrow (t) : I ⋙ (w.west t).text ⟶ I ⋙ (w.east t).text := {
    app p := (ll p).perform t
    naturality p q f := (gc.score.follows (ll p) (ll q) (w.play t (I.map f))).symm
  }
  have west (t) : Printed H.mint (I ⋙ (w.west t).text) (X' t) :=
    ⟨Functor.isoWhiskerLeft I (px t).some⟩
  have east (t) : Printed H.mint (I ⋙ (w.east t).text) (Y' t) :=
    ⟨Functor.isoWhiskerLeft I (py t).some⟩
  exact (vanishing m ⟨_,hh,h⟩ h west east arrow
    (fun t p => gc.score.sings (ll p) t) (fun p => (ll p).limit) hz
    (tendsto_const_nhds.congr (fun t => (val t z hz e).1.symm))).congr
    (fun t => (val t z hz e).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
