module

public import OAI.NumberTheory.Langlands.LatticeModifications.Grill
public import OAI.NumberTheory.Langlands.LatticeModifications.Offers
public import OAI.NumberTheory.Langlands.LatticeModifications.Bite
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.GrillProof

/-!
# The rope

`Wind`: a scalar-geometric coverage law. Given geometry and bounds,
find a sketch at some depth D and a function F enlarging tiers.
Guarding the sketch at labels in level F(k) ensures that the twin
readings (product boxes at stall centers, at slightly higher aperture)
cover the link pressure at tier k.

`Rope`: a sketch with grid carrying a capture guarantee: on guarding
it we capture the tier link pressure by receipts from that grid.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}


variable {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}

variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}
variable {n : Bower l a} {m : Mode n} {f : Fleet A p}
  {M j t : ℝ} {Ω : Plaque S}

structure Episode.Booked (e : Episode I l a) (b : Banner l a)
    (K : Set S.clock.Color) (M : ℝ) : Prop where
  ci : e.U.CI
  valid : e.r.Valid e.U e.A
  part : Partition b.x b.z e.X e.Y e.A
  same : ∀ᶠ i in e.U.f, b.Same (e.r.v i)
  color : ∀ d ∈ e.A, e.r.s0.color d.col ∈ K
  total : e.total ≤ M


structure Banner.Open (b : Banner l a) (K : Set S.clock.Color) : Prop where
  ne : b.x ≠ b.z
  ordinary : a.Ordinary
  native : b.Native
  compact : IsCompact K

namespace Episode

variable (e : Episode I l a)

abbrev c (T : f.Round I) := T.cap e.r e.A
abbrev Surf (T : f.Round I) (h : T.Valid e.r e.U e.A) (v : Viewport e.U) :=
  ((e.c T).book h v).book.surface
abbrev field (v : Viewport e.U) (b : Banner l a) (t : ℝ) (W : Set (Offset S.n F)) :=
  e.r.inlet e.A v (e.r.Home e.U e.A) b.x b.z b.w t W
abbrev strip (v : Viewport e.U) (k : ℕ) (b : Banner l a) (t : ℝ) (W : Set (Offset S.n F)) :=
  e.r.inlet e.A v (e.r.berth e.U e.A k) b.x b.z b.w t W

end Episode

def Sketch.Catches (r : Sketch m) (f : Fleet A p) (b : Banner l a)
    (K : Set S.clock.Color) (M j t : ℝ) (Ω : Plaque S) (F' : ℕ → ℕ) (j' D : ℝ) : Prop :=
  ∀ {I} (e : Episode I l a), e.Booked b K M → b.Timed m r.H e.U e.r.v →
  ∀ {v : Viewport e.U}, (∀ i, v.width i = 1) →
  ∀ {k} {W}, W ⊆ (Ω : Set (Offset S.n F)) →
  ∀ {ι} [Fintype ι] {s : ι → b.Stall e.r.v},
    (∀ i, (s i).Valid e.U) → r.Guard e.U (S.levels (F' k)) W s →
  ∀ (T : f.Round I) (h : T.Valid e.r e.U e.A) {G},
    (∀ i, (e.Surf T h v).Covers G
      (e.U.sees (((s i).plaint (0,0)).twin e.A v D)) (fun _ => j'*D)) →
    (e.Surf T h v).Covers G (e.strip v k b t W) (fun _ => j*t)

def Wind (f : Fleet A p) (l : S.Scope p) : Prop :=
  ∀ {a} {b : Banner l a} {K}, b.Open K →
    ∀ {n}, n.Supports b → ∀ (m : Mode n) (M : ℝ)
      {j t j' : ℝ}, 0 < j → j < j' → 0 < t → ∀ Ω,
      ∃ D ≥ t, ∃ r : Sketch m, ∃ F', r.Catches f b K M j t Ω F' j' D

namespace Episode
variable (e : Episode I l a) (T : f.Round I)

abbrev press (b : Banner l a) := Printer b (T.stage S) e.r e.X e.Y

abbrev tube (v : Viewport e.U) (w : ℝ) (u : T.Slices e.r e.A) :=
  ((e.c T).sound v).tube v.W u w

abbrev pile (v : Viewport e.U) (w : ℝ) {β : Type} [Fintype β] (u : β → T.Slices e.r e.A) :=
  Finset.univ.sup (fun i => e.tube T v w (u i))

end Episode

structure Rope (f : Fleet A p) (b : Banner l a)
    (K : Set S.clock.Color) (M j t : ℝ) (Ω : Plaque S) (m : Mode n) where
  sketch : Sketch m
  tier : ℕ → ℕ
  grid : PriceGrid
  w : ℝ
  thick : j*t < w
  fits : ∀ q ∈ grid, (qfare q).Fits b.j
  capture {I : Type} (e : Episode I l a) (book : e.Booked b K M)
    (tim : b.Timed m sketch.H e.U e.r.v)
    {v : Viewport e.U} (hv : ∀ i, v.width i = 1)
    {k : ℕ} {W : Set (Offset S.n F)} (sub : W ⊆ (Ω : Set (Offset S.n F)))
    {ι : Type} [Fintype ι] {s : ι → b.Stall e.r.v}
    (valid : ∀ i, (s i).Valid e.U)
    (guarded : sketch.Guard e.U (S.levels (tier k)) W s)
    (T : f.Round I) [∀ i, Subsingleton (Eval (T.C i))]
    (h : T.Valid e.r e.U e.A) {P : e.press T b}
    (issues : P.Offers e.U)
    {G : _} (le : ∀ i q, q ∈ grid →
      e.tube T v w (P.sale book.part ((s i).plaint (qfare q))) ≤ G) :
    (e.Surf T h v).Covers G (e.strip v k b t W) (fun _ => j*t)

section

omit [GenericKit] [Serre.Available]

private lemma roundup {j : ℚ} {a : ℝ} (h : a ∈ Set.Ioc 0 (j:ℝ)) {ε : ℝ} (g : 0 < ε) :
    ∃ q : ℚ, (q:ℝ) ∈ Set.Ioc 0 (j:ℝ) ∧ a ≤ q ∧ (q:ℝ) < a + ε := by
  obtain ⟨q,hq⟩ := exists_rat_btwn (lt_add_of_pos_right a g)
  refine ⟨min q j,?_⟩
  push_cast
  exact ⟨⟨lt_min (h.1.trans hq.1) (h.1.trans_le h.2), min_le_right ..⟩,
    le_min hq.1.le h.2, lt_of_le_of_lt (min_le_left ..) hq.2⟩

open Classical in
private lemma rational_grid {j : ℚ} (h : 0 < (j:ℝ)) {j' : ℝ} (g : (j:ℝ) < j') :
    ∃ grid : PriceGrid, GridSet j j' (grid.image qfare) := by
  obtain ⟨s,m,lift⟩ := gridSet h g
  have aux (p : s) :
      ∃ q : ℚ × ℚ, let t := qfare q
        (t.1 ∈ Set.Ioc 0 (j:ℝ) ∧ t.2 ∈ Set.Ioc 0 (j:ℝ) ∧ t.1+t.2 < j') ∧
        p.val.1 ≤ t.1 ∧ p.val.2 ≤ t.2 := by
    obtain ⟨hp,hz,lt⟩ := m p p.2
    obtain ⟨x,hx,le₁,v⟩ := roundup hp (half_pos (sub_pos.mpr lt))
    obtain ⟨y,hy,le₂,w⟩ := roundup hz (half_pos (sub_pos.mpr lt))
    exact ⟨(x,y),⟨hx,hy,show (x:ℝ) + y < j' by linarith⟩,le₁,le₂⟩
  choose q hq using aux
  refine ⟨Finset.univ.image q, ?_, ?_⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨p,-,rfl⟩ := Finset.mem_image.mp hu
    exact (hq p).1
  · intro a ha b hb lt
    obtain ⟨p,hp,x,y⟩ := lift _ ha _ hb lt
    exact ⟨qfare (q ⟨p,hp⟩),Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      x.trans (hq ⟨p,hp⟩).2.1,y.trans (hq ⟨p,hp⟩).2.2⟩

end

variable [VelocityKit.{0}]

theorem Wind.rope (law : Wind f l) (hf : f.Rigorous)
    (hb : b.Open K) (hn : n.Supports b) (m : Mode n)
    (M : ℝ) (hj : 0 < j) (lt : j < b.j) (ht : 0 < t) (Ω : Plaque S) :
    Nonempty (Rope f b K M j t Ω m) := by
  classical
  obtain ⟨u,ju,ub⟩ := exists_rat_btwn lt
  obtain ⟨G,g⟩ := rational_grid (hj.trans ju) ub
  obtain ⟨D,hD,r,tier,c⟩ := law hb hn m M hj ju ht Ω
  have pos := ht.trans_le hD
  refine ⟨⟨r,tier,G,u*D,?_,?_,?_⟩⟩
  · exact (mul_lt_mul_of_pos_right ju ht).trans_le
      (mul_le_mul_of_nonneg_left hD (hj.trans ju).le)
  · intro q hq
    obtain ⟨x,y,z⟩ := g.1 _ (Finset.mem_image_of_mem _ hq)
    exact ⟨x.1,y.1,z⟩
  intro I e book tim v hv k W sub ι _ s valid guarded T _ h P issues X le
  apply c e book tim hv sub valid guarded T h
  intro i
  let fire : Fire v b.j :=
    ⟨D,u,⟨1,one_pos, Eventually.of_forall (fun i => (hv i).ge)⟩,pos,hj.trans ju,ub⟩
  have := book.ci
  apply (issues.twin_cover book.part h (T.vocally hf)
    (d := (s i).plaint (0,0)) (valid i).reads (valid i).nears fire g).up
  change (G.image qfare).sup (fun q =>
    e.tube T v (u*D) (P.sale book.part ((s i).plaint q))) ≤ X
  apply Finset.sup_le
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  exact le i x hx

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
