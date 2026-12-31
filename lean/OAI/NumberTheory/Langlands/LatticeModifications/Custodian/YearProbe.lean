module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearCharges
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Twins
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.UniformReads
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.PairedMeter

/-!
# Squeeze and movement via stencil tests

* Turn sampled cost criteria into reads.
* A countable family of stencils, read at source/target widths (pointwise in
  untrimmed mark sequences), recovers a squeeze.
* Westgoing unary insertion: if the stencil shifts sample the target fee,
  and the unshifted stencil demands are covered by the source fee, then
  delivery on unary panels gives delivery on joint panels. Dually for
  reporting, provided the shifts are covered by the target fee together
  with insert cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply Pillar
open scoped Ac Topology
open Slots Epic.Crate Register

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {X : Type*} {Y : Type*} {Z : Type*}
variable {U : UFrame I} {book : Books h.gears}

open Holders

variable {J : Type*} {e : U.Epoch} {A B H : I → Tokens}

set_option backward.isDefEq.respectTransparency.types false in
theorem Booklet.Charges.reads {W : ℝ}
    {l : Booklet h book X} {a : X → ℝ} {f : J → X → ℝ}
    {P : Receipt h A} {Q : J → Receipt h A} {c : Cash U}
    (p₁ : l.Charges e A a P) (p₂ : ∀ j, l.Charges e A (f j) (Q j))
    (u : l.Uses e W A) (k : Affordable (l.coin U A) c)
    (r : SamplesFee U (l.cost e A) f a) :
    Holders.Reads c P Q := by
  intro ε he
  obtain ⟨K, hK, h⟩ := k.change_unit
  have δ := half_pos (div_pos he hK)
  obtain ⟨s, m⟩ := r _ δ
  refine ⟨s, ?_⟩
  have low := (u.meet s f Q (fun j _ => p₂ j)).gap p₁ u
  filter_upwards [h, m, low.eventually (gt_mem_nhds δ)] with i hi mi gi
  apply (hi _ (gap_nonneg ..)).trans
  apply (le_div_iff₀ hK).mp
  exact (sub_lt_iff_lt_add.mp gi).le.trans
    ((add_le_add le_rfl mi).trans (by rw [add_halves]))

namespace Almanac
variable (v : Almanac h book X Y Z)

/-- Panel probe, built using only unary data, charging the requirement. -/
def probe (e : U.Epoch) (t : Stencil X Y) : h.Panel :=
  (h.pair v.S v.T (v.west.panel e t.west) (v.east.panel e t.east)).pull (t.off / v.W)

def demands (t : J → Stencil X Y) : J → Z → ℝ :=
  fun j => (t j).req v.l v.r

theorem demands_swap (t : J → Stencil X Y) :
    v.swap.demands (fun j => (t j).swap) = v.demands t :=
  funext fun _ => Stencil.req_swap ..

/-- Better behavior on a station: tests come from green unary panels. -/
structure Vivid (s : Station I) (e : s.U.Epoch) (t : Stencil X Y) : Prop
    extends t.Good where
  left : h.Green (s.onSlots v.S) (v.west.panel e t.west)
  right : h.Green (s.onSlots v.T) (v.east.panel e t.east)

/-- Every occurrence at nominal width. -/
def Samples (s : Station I) (e : s.U.Epoch) (x : Qty)
    (t : J → Stencil X Y) (a : Z → ℝ) :=
  ∀ A m, OrdMark s.wild x A m →
    SamplesFee s.U (v.joint.cost e A) (v.demands t) a

def Entails (s : Station I) (e : s.U.Epoch) (x : Qty)
    (a : Z → ℝ) (t : J → Stencil X Y) :=
  ∀ A m, OrdMark s.wild x A m →
    EntailsFee s.U (v.joint.cost e A) a (v.demands t)

variable {v}
variable {a b : Z → ℝ} {t : J → Stencil X Y}

theorem Entry.probe (k : v.Entry e A) {t} (z : Stencil.Good t) :
    v.joint.Charges e A (t.req v.l v.r) ((v.probe e t).on A) :=
  (k.product (k.west.panel z.west) (k.east.panel z.east)).pull k.joint z.off

variable {c l r : Cash U}

set_option backward.isDefEq.respectTransparency.types false in
theorem Loaded.reads (k : v.Loaded e A c l r)
    (ht : ∀ j, (t j).Good) {P : Receipt h A} (hp : v.joint.Charges e A a P)
    (sam : SamplesFee U (v.joint.cost e A) (v.demands t) a) :
    Holders.Reads c P (fun j => (v.probe e (t j)).on A) :=
  hp.reads (fun j => k.probe (ht j)) k.joint k.total sam

set_option backward.isDefEq.respectTransparency.types false in
theorem Loaded.below (k : v.Loaded e A c l r)
    (ht : ∀ j, (t j).Good) {P : Receipt h A} (hp : v.joint.Charges e A a P)
    (ent : EntailsFee U (v.joint.cost e A) a (v.demands t)) (j) :
    c.Light P ((v.probe e (t j)).on A) :=
  hp.light (k.probe (ht j)) k.joint k.total (ent j)

section Squeeze
variable {s : Station I} {e : s.U.Epoch} {x y : Qty}

theorem Vivid.secure {t} (z : v.Vivid s e t)
    (k : h.Paired s v.S v.T) (hx : s.F.White x) (hy : s.F.White y) :
    h.Secure s x y (v.probe e t) (v.probe e t) :=
  ((k.green z.left z.right).secure k.valid hx hy).pull _

theorem Gross.sampled [s.U.CI] [Countable J] (g : v.Gross s e)
    (ha : SmallFee a) (ht : ∀ j, (t j).Good) (sam : v.Samples s e x t a) :
    h.Sampled s x (v.joint.panel e a) (v.probe e ∘ t) :=
  sampled_of_reads fun _ _ z => (g.usage z).reads ht ((g.usage z).joint.panel ha) (sam _ _ z)

theorem Gross.squeeze [s.U.CI] [Countable J] (g : v.Gross s e)
    (k : h.Paired s v.S v.T)
    (ha : SmallFee a) (ht : ∀ j, v.Vivid s e (t j))
    (sam : v.Samples s e y t a) (ent : v.Entails s e x a t) :
    Squeeze s x y (v.joint.panel e a).screen (v.joint.panel e a).screen := by
  have sal := v.joint.panel_sal e a
  have fs := frames k.valid sal
  by_cases hx : s.F.White x
  case neg => exact .mono (fun _ _ z => (hx z.white).elim) .bot (fs.ordLE fs)
  by_cases hy : s.F.White y
  case neg => exact .mono (fs.ordLE fs) .top (fun _ _ z => (hy z.white).elim)
  have good := fun j => (ht j).toGood
  exact ((g.sampled ha good sam).secure k.valid sal
    (fun j => (ht j).secure k hx hy)
    (fun j _ _ z => (g.usage z.wild).below good ((g.usage z.wild).joint.panel ha)
      (ent _ _ z.wild) j)).screen

end Squeeze

/-- A single insertion in the western slots. Currencies needn't be canonical,
and words needn't be ordinary. -/
structure Passage (v : Almanac h book X Y Z) (e : U.Epoch)
    (A B H : I → Tokens) (c l r : Cash U) : Prop where
  src : v.Loaded e A c l r
  tgt : v.Loaded e B c l r
  twins : h.Twins v.S v.T A B H c l r

theorem Gross.passage {s : Station I} {e : s.U.Epoch} {x y m}
    (g : v.Gross s e) (k : h.Paired s v.S v.T)
    (ax : OrdMark s x A m) (by_ : OrdMark s y B m)
    (cat : ∀ᶠ i in s.U.f, CatWords (A i) (H i) (B i))
    (west : ∀ᶠ i in s.U.f, (H i).onSlots v.S = H i) :
    v.Passage e A B H (h.cash s m)
      (h.cash (s.onSlots v.S) (markers m v.S)) (h.cash (s.onSlots v.T) (markers m v.T)) :=
  ⟨g.usage ax.wild, g.usage by_.wild, k.twins ax by_ cat west⟩

namespace Passage
variable {E : Battery M} {f : StepOp H E} {d : X → ℝ} {P Q : h.Panel}
variable (k : v.Passage e A B H c l r)
include k

theorem delivers (u : RankOne M U E)
    (hp : v.joint.Charges e A a (P.on A)) (hq : v.joint.Charges e B b (Q.on B))
    (ht : ∀ j, (t j).Good) (hd : SmallFee d)
    (ent : EntailsFee U (v.joint.cost e A) a (v.demands t))
    (sam : SamplesFee U (v.joint.cost e B) (v.demands (fun j => (t j).shift d)) b)
    (pay : ∀ j, h.Delivers l (words A v.S) (words B v.S) f
      (v.west.panel e (t j).west) (v.west.panel e ((t j).west + d))) :
    h.Delivers c A B f P Q :=
  k.twins.delivers_read (r := fun j => (t j).off / v.W)
    (G := fun j => v.east.panel e (t j).east) u
    (k.tgt.reads (fun j => (ht j).shift hd) hq sam)
    (k.src.below ht hp ent) pay

theorem baseline (hd : SmallFee d) :
    v.joint.Charges e B (d ∘ v.l) ((h.pair v.S v.T (v.west.panel e d) ⊤).on B) := by
  rw [show d ∘ v.l = combined v.l v.r d 0 from funext fun _ => (add_zero _).symm]
  exact k.tgt.product (k.tgt.west.panel hd) k.tgt.east.top

theorem reports (u : RankOne M U E)
    (hp : v.joint.Charges e A a (P.on A)) (hq : v.joint.Charges e B b (Q.on B))
    (ht : ∀ j, (t j).Good) (hd : SmallFee d)
    (sam : SamplesFee U (v.joint.cost e A) (v.demands t) a)
    (ent : EntailsFee U (v.joint.cost e B) (b ⊔ d ∘ v.l)
      (v.demands (fun j => (t j).shift d)))
    (base : h.Delivers l (words A v.S) (words B v.S) f ⊤ (v.west.panel e d))
    (test : ∀ j, h.Listens l (words A v.S) (words B v.S) f
      (v.west.panel e (t j).west) (v.west.panel e ((t j).west + d))) :
    h.Reports c A B f P Q :=
  k.twins.reports (r := fun j => (t j).off / v.W)
    (G := fun j => v.east.panel e (t j).east) u (k.twins.base u base)
    (k.src.reads ht hp sam)
    (k.tgt.below (fun j => (ht j).shift hd) (hq.inf (k.baseline hd)) ent)
    test
    (fun j => (k.src.east.panel (ht j).east).thick k.src.east k.src.right)

end Passage

end Almanac

namespace Booklet.Uses
variable {l : Booklet h book X} {W : ℝ} {a b : X → ℝ} {f : J → X → ℝ}

set_option backward.isDefEq.respectTransparency.types false in
/-- Strengthening an entailing charge. -/
theorem entails (u : l.Uses e W A)
    (ha : SmallFee a) (hb : SmallFee b) (hf : ∀ j, SmallFee (f j))
    (hae : EntailsFee U (l.cost e A) a f) (le : a ≤ b) :
    EntailsFee U (l.cost e A) b f := by
  intro j
  exact ((u.panel hb).light_iff (u.panel (hf j)) u).mp
    (((u.panel hb).anti (u.panel ha) u (.refl _) le).trans
      (((u.panel ha).light_iff (u.panel (hf j)) u).mpr (hae j)))

set_option backward.isDefEq.respectTransparency.types false in
theorem entails_max (u : l.Uses e W A)
    (ha : SmallFee a) (hf : ∀ j, SmallFee (f j))
    (hae : EntailsFee U (l.cost e A) a f) (s : Finset J) :
    Tendsto (l.penalty e A a (maxFee s f)) U.f (𝓝 0) := by
  apply ((u.panel ha).light_iff
    (u.meet s f _ (fun j _ => u.panel (hf j))) u).mp
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty]
    exact Cash.light_of_le (.of_forall fun _ => le_top)
  | @insert j s _ ih =>
    simp only [Finset.inf_insert]
    exact (((u.panel ha).light_iff (u.panel (hf j)) u).mpr (hae j)).inf_right ih

theorem samples (u : l.Uses e W A)
    (ha : SmallFee a) (hf : ∀ j, SmallFee (f j))
    (hae : EntailsFee U (l.cost e A) a f)
    (z : ∀ ε > 0, ∃ s : Finset J,
      ∀ᶠ t in U.f, l.cost e A a t ≤ l.cost e A (maxFee s f) t + ε) :
    SamplesFee U (l.cost e A) f a := by
  intro ε he
  obtain ⟨s, hs⟩ := z _ (half_pos he)
  refine ⟨s, ?_⟩
  filter_upwards [hs, (u.entails_max ha hf hae s).eventually
    (gt_mem_nhds (half_pos he))] with t ht k
  rw [sup_comm]
  change l.cost e A (a ⊔ _) t - _ < ε / 2 at k
  linarith only [ht, k]

theorem samples_lower (u : l.Uses e W A)
    (ha : SmallFee a) (hb : SmallFee b) (hf : ∀ j, SmallFee (f j))
    (sam : SamplesFee U (l.cost e A) f a) (le : b ≤ a) :
    SamplesFee U (l.cost e A) f b := by
  intro ε he
  obtain ⟨s, hs⟩ := sam _ he
  refine ⟨s, ?_⟩
  have m := SmallFee.maxFee s f (fun j _ => hf j)
  filter_upwards [hs, u.room ha, u.room hb, u.room m, u.fiscal] with t ht ra rb rm fisc
  obtain ⟨_, p⟩ := fisc
  exact (penalty_le_right p.special.healthy rm rb ra le).trans ht

end Booklet.Uses

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
