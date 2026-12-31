module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Tube
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Band
import OAI.NumberTheory.Langlands.CoreBasic

/-!
# Band relay
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open CategoryTheory.Langlands

open Filter Set
open scoped Topology

set_option autoImplicit false

open Crystal.Singer
open scoped Classical

universe u
variable {I K : Type u} {J : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
  {R : J → Type} [∀ j, Fintype (R j)]

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [Serre.Available.{u}]
  [∀ i, TauDepth (C i)]
  {S : Type}

/-!
## Relaying voice tags
-/

section
namespace Tube

variable {f : Fuses V U W}
  {X : ∀ j, R j → Voice U C S} {x : Voice W (fun k => C (f.inner k)) S}
  (t : Tube f X x)

variable {L : ∀ j, R j → Roll I}
  {b : ∀ j, R j → I → Tempo} {b' : K → Tempo}
  {c g : J → I → ℝ}
  {κ : Type}
  {d : ℕ} {P : Program S}

/-- Pass sticker units to the press. -/
def coin (c : J → I → ℝ) (k : K) := t.rate k * c (f.outer k) (f.inner k)

def tags (T : ∀ j r, (X j r).Tags (L j r).L) : x.Tags (bookroll f L).L :=
  fun k l => t.send k l.1 (T (f.outer k) l.1 (f.inner k) l.2)

def tagsAt (T : ∀ j r, (X j r).TagsAt (L j r).L κ) : x.TagsAt (bookroll f L).L κ :=
  fun k l s => t.send k l.1 (T (f.outer k) l.1 (f.inner k) l.2 s)

variable [∀ i, (len (C i)).DepthBounded]
  (hb : ∀ᶠ k in W.f, ∀ r, b' k = b (f.outer k) r (f.inner k))
include hb

lemma tiles [Fintype κ] {p : ∀ j r, Pitches (L j r).L κ}
    {v : ∀ j r i, (L j r).L i → ℝ} {ε : ℝ}
    {T : ∀ j r, (X j r).TagsAt (L j r).L κ}
    (h : ∀ᶠ j in V.f, ∀ r,
      (X j r).Tiles (b j r) ε (c j) (v j r) (p j r) (T j r)) :
    x.Tiles b' ε (t.coin c) (fun _ l => v _ l.1 _ l.2) (pitches f L p) (t.tagsAt T) where
  valid := by
    filter_upwards [rackwise f (h.mono fun _ h' r => (h' r).valid), hb, t.works]
      with k hk b_eq works l
    rw [b_eq l.1]
    exact ⟨fun _ _ hs => (works l.1).mono ((hk l.1 l.2).1 hs),
      fun s => (works l.1).killed ((hk l.1 l.2).2 s)⟩
  cap B hB := by
    filter_upwards [rackwise f (h.mono fun _ h' r => (h' r).cap B hB), t.works, t.rate_pos]
      with k hk works pos l
    rw [coin, mul_assoc]
    exact ((works l.1).box pos.le ..).trans (mul_le_mul_of_nonneg_left (hk l.1 l.2) pos.le)

variable [Fintype S] {p : ∀ j r, Pitches (L j r).L S}

lemma rapid {T : ∀ j r, (X j r).Tags (L j r).L}
    (h : ∀ᶠ j in V.f, ∀ r,
      (X j r).Rapid (b j r) d P (g j) (c j) (p j r) (T j r)) :
    x.Rapid b' d P (sand f g) (t.coin c) (pitches f L p) (t.tags T) where
  cal := t.cal (h.mono fun _ h' r => (h' r).cal)
  valid := by
    filter_upwards [rackwise f (h.mono fun _ h' r => (h' r).valid), hb, t.works]
      with k hk b_eq works l
    rw [b_eq l.1]
    exact (works l.1).killed (hk l.1 l.2)
  cap := by
    filter_upwards [rackwise f (h.mono fun _ h' r => (h' r).cap), t.works, t.rate_pos]
      with k hk works pos l
    rw [coin, mul_assoc]
    exact ((works l.1).cap pos.le _).trans (mul_le_mul_of_nonneg_left (hk l.1 l.2) pos.le)
  reaches := by
    refine t.lift_of ?_ (h.mono fun _ h' r => (h' r).reaches)
    filter_upwards [hb, t.works] with k b_eq works
    rw [press, bookroll_sup]
    refine Finset.sup_congr rfl fun r _ => ?_
    rw [b_eq r, (works r).fsup]
    exact Finset.sup_congr rfl fun _ _ => ((works r).lower ..).symm

lemma chorus {n : Type} [Fintype n]
    {q : n → ∀ j r, Pitches (L j r).L S}
    {T : ∀ j r, (X j r).TagsAt (L j r).L (n × S)}
    (h : ∀ᶠ j in V.f, ∀ r,
      (X j r).Chorus (b j r) P (c j) (p j r) (fun i => q i j r) (T j r)) :
    x.Chorus b' P (t.coin c) (pitches f L p) (fun i => pitches f L (q i)) (t.tagsAt T) where
  tiles := t.tiles hb (h.mono fun _ h' r => (h' r).tiles)
  lands := by
    refine t.dock_of ?_ (h.mono fun _ h' r => (h' r).lands)
    filter_upwards [t.works] with k works
    rw [press, bookroll_sup]
    exact Finset.sup_congr rfl fun r _ => ((works r).fsup ..).symm

omit [∀ i, (len (C i)).DepthBounded] [Fintype S] in
private lemma batch (T : ∀ j r, (X j r).TagsAt (L j r).L S)
    (F : ∀ j r i, Finset ((L j r).L i)) (s) :
    ∀ᶠ k in W.f, x.batch b' (t.tagsAt T)
        (fun k => Finset.univ.sigma fun r => F (f.outer k) r (f.inner k)) s k =
      t.press (fun j r => (X j r).batch (b j r) (T j r) (F j r) s) k := by
  filter_upwards [hb, t.works] with k b_eq works
  rw [Voice.batch, press, Finset.sup_sigma]

  refine Finset.sup_congr rfl fun r _ => ?_
  rw [Voice.batch, b_eq r, (works r).fsup]
  exact Finset.sup_congr rfl fun _ _ => ((works r).lower ..).symm

lemma gentle (inj : Function.Injective fun k => (f.outer k, f.inner k))
    {T : ∀ j r, (X j r).TagsAt (L j r).L S}
    (h : ∀ᶠ j in V.f, ∀ r,
      (X j r).Gentle (b j r) d P (g j) (c j) (p j r) (T j r)) :
    x.Gentle b' d P (sand f g) (t.coin c) (pitches f L p) (t.tagsAt T) where
  cal := t.cal (h.mono fun _ h' r => (h' r).cal)
  tiles := t.tiles hb (h.mono fun _ h' r => (h' r).tiles)
  debt := by
    obtain ⟨v, hv⟩ := pickRack (h.mono fun _ h' r => (h' r).debt)
    refine ⟨t.press v, t.base_press (hv.mono fun _ h' r => (h' r).1), fun δ hδ => ?_⟩
    filter_upwards [rackwise f (hv.mono fun _ h' r => (h' r).2 δ hδ), hb, t.works, t.rate_pos]
      with k hk b_eq works pos l
    obtain ⟨r,l⟩ := l
    rw [b_eq r, tagsAt, ← (works r).lower, coin, mul_assoc, mul_left_comm δ]
    refine le_trans ?_ <| ((works r).gap_le ..).trans (mul_le_mul_of_nonneg_left (hk r l) pos.le)
    exact gap_anti_right (Finset.le_sup_of_le (Finset.mem_univ r) le_rfl) _
  select q hq cost nonneg := by
    obtain ⟨cost', nn, eq⟩ := exists_cost f L inj cost nonneg
    obtain ⟨F, hF⟩ := pickRack (h.mono fun j h' r => (h' r).select q hq _ (nn j r))
    refine ⟨_, t.lift_of (t.batch hb T F _) (hF.mono fun _ h' r => (h' r).1),
      fun s hs => t.dock_of (t.batch hb T F _) (hF.mono fun _ h' r => (h' r).2.1 s hs), ?_⟩
    filter_upwards [rackwise f (hF.mono fun _ h' r => (h' r).2.2), t.rate_pos,
      t.money_sand (g := g)] with k hk pos money
    rw [Finset.sum_sigma, bookroll_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [money r, coin, mul_assoc, mul_assoc (t.rate k), mul_assoc (t.rate k)]
    apply mul_le_mul_of_nonneg_left _ pos.le
    simpa only [eq] using hk r

end Tube

end

/-!
## Band receipt relay
-/

section
open Depths (Killed)
open scoped Ac

section

variable {D : Ac} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
  [SemTensor D] [TailTensor D] [StarTensor D] [WindowTensor D] {X Y Z : D}

structure Triad (h : ℝ) (g : Mor Z (X ⋆ₒ Y)) (x : Sb X) (y : Sb Y) (z : Sb Z) : Prop where
  kx : Killed h x.obj
  ky : Killed h y.obj
  kz : Killed h z.obj
  echo : g.push z = diamond h x y

end

variable [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  {n : Type}

structure Pipe (f : Fuses V U W)
    (B : ∀ j, R j → Band U C n S) (H : Band W (fun k => C (f.inner k)) n S) where
  x (i) : Tube f (fun j r => (B j r).X i) (H.X i)
  y (i) : Tube f (fun j r => (B j r).Y i) (H.Y i)
  z : Tube f (fun j r => (B j r).Z) H.Z
  tempo : ∀ᶠ k in W.f, ∀ r, H.b k = (B (f.outer k) r).b (f.inner k)
  rate i : ∀ᶠ k in W.f, z.rate k = (x i).rate k * (y i).rate k

  echo i : ∀ᶠ k in W.f, ∀ r a b c,
    Triad (H.b k).H ((B (f.outer k) r).send i (f.inner k)) a b c →
    Triad (H.b k).H (H.send i k) ((x i).send k r a) ((y i).send k r b) (z.send k r c)

namespace Pipe

variable {f : Fuses V U W}
  {B : ∀ j, R j → Band U C n S} {H : Band W (fun k => C (f.inner k)) n S}
  (p : Pipe f B H)

def coins (c : J → Coins I n) : Coins K n where
  g := sand f (fun j => (c j).g)
  x i := (p.x i).coin fun j => (c j).x i
  y i := (p.y i).coin fun j => (c j).y i
  z := p.z.coin fun j => (c j).z

variable [Fintype n] [Fintype S]
  {d : ℕ} {P : Program S} {c : J → Coins I n}
  (ne : ∀ᶠ j in V.f, Nonempty (R j))
include ne

lemma rates (h : ∀ᶠ j in V.f, ∀ r, (B j r).Rates d P (c j)) :
    H.Rates d P (p.coins c) := by
  let g := fun j => (c j).g
  have ne' : ∀ᶠ k in W.f, Nonempty (R (f.outer k)) :=
    f.together (ne.mono fun _ h' => .of_forall fun _ => h')
  filter_upwards [rackwise f h, ne', p.z.money_sand (g := g),
    eventually_all.mpr (fun i => (p.x i).money_sand (g := g)),
    eventually_all.mpr p.rate, p.z.rate_pos,

    eventually_all.mpr (fun i => (p.x i).rate_pos),
    eventually_all.mpr (fun i => (p.y i).rate_pos)]
    with k hk nr mz mx rate pz px py
  obtain ⟨r⟩ := nr
  obtain ⟨pg, cz_pos, cz, cxy⟩ := hk r
  simp only [coins, Tube.coin]
  refine ⟨pg, mul_pos pz cz_pos, ?_, fun i => ?_⟩
  · rw [mz r, cz, ← mul_assoc]
  · obtain ⟨cx_pos, cy_pos, eq, cx⟩ := cxy i
    refine ⟨mul_pos (px i) cx_pos, mul_pos (py i) cy_pos, ?_, ?_⟩
    · rw [rate i, eq, mul_mul_mul_comm]
    · rw [mx i r, cx, ← mul_assoc]

lemma sings (inj : Function.Injective fun k => (f.outer k, f.inner k))
    {m : ∀ j, R j → ℝ} {a : ℝ}
    (hm : Tendsto (fun j => ∑ r, m j r) V.f (𝓝 a))
    (h : ∀ᶠ j in V.f, ∀ r, (B j r).Sings d P (c j) (m j r)) :
    H.Sings d P (p.coins c) a := by
  obtain ⟨L, hL⟩ := pickRack (h.mono fun _ h' r => (h' r).2)
  obtain ⟨v, hv⟩ := pickRack (hL.mono fun _ h' r => (h' r).2)
  obtain ⟨q, hq⟩ := pickRack hv
  obtain ⟨x, hx⟩ := pickRack hq
  obtain ⟨y, hy⟩ := pickRack hx
  obtain ⟨z, hz⟩ := pickRack hy
  refine ⟨p.rates ne (h.mono fun _ h' r => (h' r).1),
    bookroll f L, bookroll_count _ _ (hL.mono fun _ h' r => (h' r).1) hm,
    pitches f L v, (fun i => pitches f L fun j r => q j r i),
    (fun i => (p.x i).tags fun j r => x j r i),
    (fun i => (p.y i).tagsAt fun j r => y j r i), p.z.tagsAt z,
    (fun i => (p.x i).rapid p.tempo (hz.mono fun _ h' r => (h' r).1 i)),
    (fun i => (p.y i).gentle p.tempo inj (hz.mono fun _ h' r => (h' r).2.1 i)),
    p.z.chorus p.tempo (hz.mono fun _ h' r => (h' r).2.2.1), fun i => ?_⟩
  filter_upwards [p.echo i, p.tempo, rackwise f (hz.mono fun _ h' r => (h' r).2.2.2 i),
    rackwise f (hz.mono fun _ h' r => ((h' r).1 i).valid),
    rackwise f (hz.mono fun _ h' r => ((h' r).2.1 i).tiles.valid),
    rackwise f (hz.mono fun _ h' r => (h' r).2.2.1.tiles.valid)]
    with k echo tempo eq kx ky kz l s
  obtain ⟨r,l⟩ := l
  refine (echo r _ _ _ ?_).echo
  rw [tempo r]
  exact ⟨kx _ _, (ky _ _).2 _, (kz _ _).2 _, eq _ _ _⟩

end Pipe

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
