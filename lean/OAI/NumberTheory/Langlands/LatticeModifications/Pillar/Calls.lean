module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Hop
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Interpolating shelves for strings of motions

Two endpoints are priced. In between them we have consecutive
subwords of known width. Then the middle point gets the interpolated
width; cone convexity gives the interpolated fee. Used to assemble a
string from its two substrings.

No assumption of validity of the *increment*, only the endpoints, in
any interpolation lemma.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Supply Filter

private theorem interp {α : Type*} (x u : α → ℝ) {k n : ℕ} (hk : 0 < k) :
    (((k + n : ℕ) : ℝ)⁻¹ •
      ((n : ℝ) • x + (k : ℝ) • (x + (k+n) • u))) = x + k • u := by
  have h : k+n ≠ 0 := by omega
  have p : (k : ℝ) + n ≠ 0 := by exact_mod_cast h
  ext i
  simp only [Pi.smul_apply, Pi.add_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add]
  rw [inv_mul_eq_iff_eq_mul₀ p]
  ring

namespace Orchard
variable {σ : Type} {O : Orchard σ} {k n : ℕ}

lemma Valid.interp (hk : 0 < k) {a b : O.Fee}
    (h : O.Valid a) (h' : O.Valid (a+(k+n) • b)) :
    O.Valid (a+k • b) := by
  rw [← Pillar.interp _ _ (n := n) hk]
  exact ((h.smul (Nat.cast_nonneg _)).add (h'.smul (Nat.cast_nonneg _))).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma Sound.interp_wide (s : O.Sound) (hk : 0 < k) (hn : 0 < n)
    {x u} (h : O.wide x) (h' : O.wide (x+(k+n) • u)) :
    O.wide (x+k • u) := by
  rw [← Pillar.interp _ _ (n := n) hk]
  exact s.wide_smul (s.wide_add (s.wide_smul h (Nat.cast_pos.mpr hn))
    (s.wide_smul h' (Nat.cast_pos.mpr hk)))
    (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))

lemma Live.interp (s : O.Sound) (hk : 0 < k) (hn : 0 < n)
    {x u} {a b : O.Fee} (h : O.Live x a) (h' : O.Live (x+(k+n) • u) (a+(k+n) • b)) :
    O.Live (x+k • u) (a+k • b) := by
  rw [← Pillar.interp x u (n := n) hk, ← Pillar.interp a b (n := n) hk]
  exact ((h.smul s (Nat.cast_pos.mpr hn)).add (h'.smul s (Nat.cast_pos.mpr hk)) s).smul s
    (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))

end Orchard

namespace Annual
variable {I : Type} {s : Station I}
variable {A B C Y Z D : I → Tokens} {m : I → Marker} {x y w : Qty}

def Cat (s : Station I) (A Y B : I → Tokens) :=
  ∀ᶠ i in s.U.f, CatWords (A i) (Y i) (B i)

lemma Later.cat (f : Later s A Y B m) : Cat s A Y B := by
  filter_upwards [f.1.disj, f.2] with i hi ei
  exact ⟨hi,ei.symm⟩

lemma Later.split (f : Later s A D C m) (d : Cat s Y Z D) :
    ∃ B, Later s A Y B m ∧ Later s B Z C m := by
  let B i := A i ∪ Y i
  have e : ∀ᶠ i in s.U.f, CatWords (A i) (Y i) (B i) ∧ CatWords (B i) (Z i) (C i) := by
    filter_upwards [d, f.cat] with i di ci
    exact deg_three (by rw [add_assoc, di.add, ci.add])
  refine ⟨B,
    ⟨⟨e.mono fun _ h => h.1.disj, ?_⟩, e.mono fun _ h => h.1.eq.symm⟩,
    ⟨⟨e.mono fun _ h => h.2.disj, ?_⟩, e.mono fun _ h => h.2.eq.symm⟩⟩
  · filter_upwards [d, f.1.before] with _ di hi using hi.mono di.left (by rfl)
  · filter_upwards [d, f.1.before] with _ di hi using hi.mono di.right (by rfl)

lemma Cat.left (h : Cat s A Y B) : ∀ᶠ i in s.U.f, A i ⊆ B i :=
  h.mono fun _ e => e.left

lemma Cat.right (h : Cat s A Y B) : ∀ᶠ i in s.U.f, Y i ⊆ B i :=
  h.mono fun _ e => e.right

lemma Cat.width (h : Cat s A Y B) :
    ∀ᶠ i in s.U.f, (A i).width + (Y i).width = (B i).width :=
  h.mono fun _ e => by rw [← e.eq, Tokens.width_union e.disj]

lemma Cat.add (h : Cat s A Y B)
    (ha : HasWidth s.U s.F A x) (hy : HasWidth s.U s.F Y y) :
    HasWidth s.U s.F B (x+y) :=
  (ha.add hy).congr h.width

lemma Cat.near (h : Cat s A Y B)
    (ha : Near s (fun i => (A i).width) x) (hy : HasWidth s.U s.F Y y) :
    Near s (fun i => (B i).width) (x+y) where
  supports := ha.supports.add hy.supports
  current := by
    filter_upwards [h.width,ha.current,hy.current] with _ e ca cy
    rw [← e]
    exact ca.add cy
  le := by
    filter_upwards [h.width,ha.le,hy.le] with _ e ca cy
    rw [← e]
    exact add_le_add ca cy
  upper c ε hε := by
    have k := (tendsto_pi_nhds.mp hy.tendsto c).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
    filter_upwards [h.width,ha.upper c _ (half_pos hε),k] with i e ca cy
    change (Y i).width c < y c + _ at cy
    rw [← e,Pi.add_apply,Pi.add_apply]
    linarith

lemma Cat.mark_through (h : Cat s A Y B) (l : Lax s)
    (ha : OrdMark s x A m) (hy : HasWidth s.U s.F Y y) (hy0 : 0 ≤ y)
    (hc : OrdMark s w C m) (hbc : ∀ᶠ i in s.U.f, B i ⊆ C i) :
    OrdMark s (x+y) B m where
  white := {
    supports := ha.white.supports.add hy.supports
    nonneg := add_nonneg ha.white.nonneg hy0
    positive := by
      intro r hr
      obtain ⟨k,hk⟩ := ha.white.positive r hr
      exact ⟨k, add_pos_of_pos_of_nonneg hk (hy0 _)⟩ }
  width := h.near ha.width hy
  allowed := hc.allowed.mono hbc
  marked := by
    filter_upwards [ha.marked,hc.marked,hbc,h.left] with _ a c bc ab
    exact ⟨c.1.mono bc (a.1.subset.trans ab),c.2⟩
  gate := ha.gate
  trim := l _ _ hbc hc.trim
  plain := by
    filter_upwards [hc.plain,hbc] with _ p s using p.mono s

variable {σ H : Type} [AddCommGroup H] {M : Machine I} {p : Lamps M} {O : Orchard σ}
variable {q : Annual s p O H} {h j : H}

lemma Cat.z_add (c : Cat s A Y B)
    (ha : Near s (fun i => (A i).width) x) (hy : HasWidth s.U s.F Y y) :
    q.z (h+j) B = q.z h A + q.shape (s.here y,j) := by
  unfold z
  rw [(((PIT.Station.attained_near ha).add
    (PIT.Station.attained_of_approaches hy)).congr c.width).temper_eq]
  rw [← map_add]; rfl

lemma Later.z_add_n (f : Later s A Y B m) (n : ℕ)
    (ha : q.Post h A m) (hy : HasWidth s.U s.F Y (n • w)) (j : H) :
    q.z (h+n • j) B = q.z h A + n • q.shape (s.here w,j) := by
  obtain ⟨_,a⟩ := ha.mark
  rw [f.cat.z_add a.width hy, map_nsmul]
  rw [← map_nsmul q.shape]; rfl

variable (q) in
/-- Endpoints for testing n steps at aperture increment j. -/
structure Walk (j : H) (n : ℕ) (Y : I → Tokens)
    (h : H) (A C : I → Tokens) (m : I → Marker) : Prop where
  start : q.Post h A m
  finish : q.Post (h+n • j) C m
  inside : ∀ k ≤ n, q.active (h + k • j)
  later : Later s A Y C m

lemma Walk.split {k n : ℕ} (g : q.Walk j (k+n) D h A C m) (d : Cat s Y Z D)
    (s₀ : O.Sound) (l : Lax s) (hw : 0 ≤ w) (hk : 0 < k) (hn : 0 < n)
    (hy : HasWidth s.U s.F Y (k • w)) (hd : HasWidth s.U s.F D ((k+n) • w)) :
    ∃ B, q.Walk j k Y h A B m ∧ q.Walk j n Z (h+k • j) B C m := by
  obtain ⟨B,f,f'⟩ := g.later.split d
  obtain ⟨_,a⟩ := g.start.mark
  obtain ⟨_,c⟩ := g.finish.mark
  have v : q.Post (h+k • j) B m := by
    refine ⟨⟨g.inside _ (by omega),?_⟩,
      _, f.cat.mark_through l a hy (nsmul_nonneg hw _) c f'.cat.left⟩
    rw [f.z_add_n k g.start hy]
    apply s₀.interp_wide hk hn g.start.ok.2
    rw [← g.later.z_add_n _ g.start hd]
    exact g.finish.ok.2

  refine ⟨B, ⟨g.start, v, fun _ hi => g.inside _ (by omega), f⟩, ⟨v, ?_, ?_, f'⟩⟩
  · rw [add_assoc, ← add_nsmul]
    exact g.finish
  · intro i hi
    rw [add_assoc, ← add_nsmul]
    exact g.inside _ (by omega)

end Annual

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar

/-!
# Coupon estimates for strings

A stamp records the inclusion expense at one endpoint when inserting
a given column. A call records expense on the diagonal of two matched
bands and a lower bound for expense high → low. Reflective variant
(path lifts for inclusions), with no live payment obligation on
the endpoint.

These are sub/super-additive under concatenation in one currency.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Studio}

namespace Cash
variable (c : Cash U)

lemma tiny {a b d : I → ℝ}
    (ha : c.pays a 0) (hb : c.pays b 0)
    (hd : ∀ᶠ i in U.f, 0 ≤ d i ∧ d i ≤ a i + b i) :
    c.pays d 0 := by
  rw [pays_iff, U.std_zero] at ha hb ⊢
  refine le_antisymm ?_ (c.exch_nonneg (hd.mono fun _ h => h.1))
  calc
    _ ≤ c.exch (fun i => a i + b i) := c.exch_le (hd.mono fun _ h => h.2)
    _ = 0 := by rw [exch_add,ha,hb,add_zero]

lemma hop {a b d e f g : I → ℝ} {r s}
    (ha : c.min r a) (hb : c.min s b)
    (hd : c.pays d s) (he : c.pays e 0) (hf : c.pays f 0)
    (hg : ∀ᶠ i in U.f, a i + b i - d i - e i - f i ≤ g i) :
    c.min r g := by
  rw [min_iff] at ha hb ⊢
  rw [pays_iff] at hd
  rw [pays_iff,U.std_zero] at he hf
  refine le_trans ?_ (c.exch_le (x := fun i => a i + b i - d i - e i - f i) hg)
  rw [exch_sub,exch_sub,exch_sub,exch_add,hd,he,hf,sub_zero,sub_zero]
  exact le_sub_iff_add_le.mpr (add_le_add ha hb)

end Cash

namespace Calls

abbrev Tab (H : I → Studio) (X : Wire H) := ∀ i, (H i).g.Cut (X i)

variable (H) (c : Cash U) {X P Y : Wire H}
  (x : Mover H P) (f : Link H X P Y)

def Stamp (A : Tab H X) (B : Tab H Y) :=
  c.pays (fun i => (H i).g.fee (x i) (A i) (f i) (B i)) 0

def Lift (A : Tab H X) (B : Tab H Y) :=
  c.pays (fun i => (H i).g.tear (x i) (A i) (f i) (B i)) 0

structure Call (A₁ A₂ : Tab H X) (B₁ B₂ : Tab H Y) (r : ℝ) : Prop where
  hi : Stamp H c x f A₁ B₁
  lo : Stamp H c x f A₂ B₂
  cross : c.min r (fun i => (H i).g.fee (x i) (A₁ i) (f i) (B₂ i))

variable {Q Z R : Wire H}

structure Relay (U : UFrame I) (H : I → Studio) {X P Y Q Z R : Wire H}
    (x : Mover H P) (y : Mover H Q) (z : Mover H R)
    (f : Link H X P Y) (g : Link H Y Q Z)
    (k : Link H X R Z) (p : Link H P Q R) : Prop where
  rankX : ∀ᶠ i in U.f, (H i).g.rank (x i).carrier = 1
  rankY : ∀ᶠ i in U.f, (H i).g.rank (y i).carrier = 1
  twine : ∀ᶠ i in U.f, z i = Spigot.twine (p i) (x i) (y i)
  square : ∀ᶠ i in U.f,
    f i ▷ₐ Q i ≫ₐ g i = (tAssoc ..).hom ≫ₐ X i ◁ₐ p i ≫ₐ k i

variable {H c x f}
  {y : Mover H Q} {z : Mover H R}
  {g : Link H Y Q Z} {k : Link H X R Z} {p : Link H P Q R}
  (h : Relay U H x y z f g k p)
  {A A' : Tab H X} {B B' : Tab H Y} {D D' : Tab H Z}
include h

lemma Relay.stamp (a : Stamp H c x f A B) (b : Stamp H c y g B D) :
    Stamp H c z k A D := by
  apply c.tiny a b
  filter_upwards [h.rankX,h.rankY,h.twine,h.square] with i hx hy e sq
  rw [e]
  exact ⟨(H i).g.cost_nonneg ..,(H i).g.fee_twine_le _ _ _ _ _ _ _ _ _ sq hx hy⟩

lemma Relay.lift (a : Lift H c x f A B) (b : Lift H c y g B D) :
    Lift H c z k A D := by
  apply c.tiny b a
  filter_upwards [h.rankX,h.rankY,h.twine,h.square] with i hx hy e sq
  rw [e]
  exact ⟨(H i).g.nick_nonneg ..,(H i).g.tear_twine_le _ _ _ _ _ _ _ _ _ sq hx hy⟩

lemma Relay.call {r s}
    (a : Call H c x f A A' B B' r) (b : Call H c y g B B' D D' s)
    (knot : c.pays (fun i => (H i).g.nick (B i) (B' i)) s) :
    Call H c z k A A' D D' r where
  hi := h.stamp a.hi b.hi
  lo := h.stamp a.lo b.lo
  cross := by
    apply c.hop a.cross b.cross knot a.hi b.lo
    filter_upwards [h.rankX,h.rankY,h.twine,h.square] with i hx hy e sq
    rw [e]
    exact (H i).g.fee_twine_hop _ _ _ _ _ _ _ _ _ sq hx hy _

end Calls

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
