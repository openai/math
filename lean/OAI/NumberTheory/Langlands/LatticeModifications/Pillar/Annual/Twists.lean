module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Calls
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Reports

/-!
# Walk wages

Any two steps compose on an interval with a single atomic increment.
Strings actually tested on a station, not composed after taking
a limit category of subobjects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
open Calls PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I}
variable {σ H : Type} [AddCommGroup H] {p : Lamps M} {O : Orchard σ}
variable {Y Z D : I → Tokens} {j : H} {k n : ℕ} {w : Qty}
variable (q : Annual s p O H)

def link (A Y B : I → Tokens) : Link q.shop (q.wire A) (q.wire Y) (q.wire B) :=
  fun i => (M.book i).mul (A i) (Y i) (B i)

def stamp (x : Button M Y)
    (m : I → Marker) (h A a) (h' B b) :=
  Stamp q.shop (q.cash m) (P := q.wire Y) x (q.link A Y B) (q.shelf h A a) (q.shelf h' B b)

def inspectFee (x : Button M Y)
    (m : I → Marker) (h A a) (h' B b) :=
  Lift q.shop (q.cash m) (P := q.wire Y) x (q.link A Y B) (q.shelf h A a) (q.shelf h' B b)

def calls (x : Button M Y)
    (m : I → Marker) (h A a) (h' B b) (w : ℝ) :=
  Call q.shop (q.cash m) (P := q.wire Y) x (q.link A Y B)
    (q.shelf h A a) (q.shelf h A (addC a w))
    (q.shelf h' B b) (q.shelf h' B (addC b w))
    (w * O.gross (q.z h A))

structure Desk (detect : Prop) (x : Button M Y) (b : O.Fee)
    (m) (h A) (h' B) : Prop where
  seals (a c) : c = a + b → O.Valid a → O.Valid c → q.stamp x m h A a h' B c
  inspect (a c) : detect → c = a + b → O.Valid a → O.Valid c →
    q.inspectFee x m h A a h' B c
  pays (a c) : c = a + b → O.Live (q.z h A) a → O.Live (q.z h' B) c →
    ∀ w, 0 < w → q.calls x m h A a h' B c w

structure Runs (detect : Prop) (j : H) (b : O.Fee) (n : ℕ)
    (x : Button M Y) : Prop where
  rank : ∀ᶠ i in s.U.f, (M.bench i).rank (x i).carrier = 1
  desks : ∀ h A B m, q.Walk j n Y h A B m →
    q.Desk detect x (n • b) m h A (h+n • j) B

variable {q}
  {x : Button M Y} {y : Button M Z} {z : Button M D} {b : O.Fee} {detect : Prop}

lemma Earns.runs (so : O.Sound) (a : q.Earns x j b)
    (d : detect → q.Detects x j b) : q.Runs detect j b 1 x where
  rank := a.rank
  desks := by
    intro h A B m g
    have r := g.finish
    rw [one_smul] at r
    rw [one_smul, one_smul]
    have t := a.clears _ _ _ _ g.start r g.later
    constructor
    · rintro u _ rfl
      exact t.carry u
    · rintro u _ h' rfl
      exact d h' _ _ _ _ g.start r g.later u
    · rintro u _ rfl hu hv v vp
      refine ⟨t.carry u hu.valid hv.valid, ?_, t.mono u hu hv v vp⟩
      have e : addC (u+b) v = addC u v + b := add_right_comm _ _ _
      rw [e]
      exact t.carry _ (hu.valid.shift so vp.le)
        (e ▸ hv.valid.shift so vp.le)

lemma Runs.submit (g : q.Runs detect j b n x) (h : q.Spans j n) :
    q.Earns x (n • j) (n • b) ∧ (detect → q.Detects x (n • j) (n • b)) := by
  have desk : ∀ h₀ A B m, q.Post h₀ A m → q.Post (h₀+n • j) B m → Later s A Y B m →
      q.Desk detect x (n • b) m h₀ A (h₀+n • j) B :=
    fun _ _ _ _ ha hb f => g.desks _ _ _ _ ⟨ha,hb,h _ ha.ok.1 hb.ok.1,f⟩
  refine ⟨⟨g.rank, ?_⟩, fun d _ _ _ _ ha hb f a =>
    (desk _ _ _ _ ha hb f).inspect a _ d rfl⟩
  intro h₀ A B m ha hb f
  have d := desk _ _ _ _ ha hb f
  exact ⟨fun a => d.seals a _ rfl,
    fun a u v w wp => (d.pays a _ rfl u v w wp).cross⟩

def joins (s : Station I) (x : Button M Y) (y : Button M Z) (z : Button M D) :=
  ∀ᶠ i in s.U.f,
    z i = Spigot.twine ((M.book i).mul (Y i) (Z i) (D i)) (x i) (y i)

lemma link_square (M : Machine I) (i : I) {A B C Y Z D : Tokens}
    (c₁ : CatWords A Y B) (c₂ : CatWords B Z C) (c : CatWords A D C) (d : CatWords Y Z D) :
    (M.book i).mul A Y B ▷ₐ M.V i Z ≫ₐ (M.book i).mul B Z C =
      (tAssoc ..).hom ≫ₐ M.V i A ◁ₐ (M.book i).mul Y Z D ≫ₐ (M.book i).mul A D C := by
  simp only [Machine.book, Machine.V, Graded.book, dite_eq_left c₁.add,
    dite_eq_left c₂.add, dite_eq_left d.add, dite_eq_left c.add]
  exact (M.R i).assoc ..

lemma Runs.join (r : q.Ready) (l : Lax s) (hw : 0 ≤ w) (hk : 0 < k) (hn : 0 < n)
    (hx : q.Runs detect j b k x) (hy : q.Runs detect j b n y)
    (d : Cat s Y Z D) (t : joins s x y z)
    (wy : HasWidth s.U s.F Y (k • w)) (wd : HasWidth s.U s.F D ((k+n) • w)) :
    q.Runs detect j b (k+n) z where
  rank := by
    filter_upwards [hx.rank,hy.rank,t] with i hi gi ei
    rw [ei]
    dsimp only [Spigot.twine]
    rw [(M.bench i).rank_tensor,hi,gi,mul_one]
  desks := by
    intro h A C m g
    obtain ⟨B,a,c⟩ := g.split d r.sound l hw hk hn wy wd
    have h₁ := hx.desks _ _ _ _ a
    have h₂ := hy.desks _ _ _ _ c
    rw [add_assoc,← add_nsmul] at h₂
    have step : Relay s.U q.shop (P := q.wire Y) (Q := q.wire Z) (R := q.wire D)
        x y z (q.link A Y B) (q.link B Z C) (q.link A D C) (q.link Y Z D) := by
      refine ⟨hx.rank, hy.rank, t, ?_⟩
      filter_upwards [a.later.cat,c.later.cat,g.later.cat,d] with _ a₁ a₂ a₃ a₄
      exact link_square _ _ a₁ a₂ a₃ a₄
    have fee (u : O.Fee) : u + (k+n) • b = (u + k • b) + n • b := by
      rw [add_nsmul,add_assoc]
    constructor
    · rintro u _ rfl hu hv
      have bt := Orchard.Valid.interp hk hu hv
      exact step.stamp (h₁.seals _ _ rfl hu bt)
        (h₂.seals _ _ (fee _) bt hv)
    · rintro u _ detects rfl hu hv
      have bt := Orchard.Valid.interp hk hu hv
      exact step.lift (h₁.inspect _ _ detects rfl hu bt)
        (h₂.inspect _ _ detects (fee _) bt hv)
    · rintro u _ rfl hu hv ω hω
      have bt : O.Live (q.z (h+k • j) B) (u+k • b) := by
        rw [a.later.z_add_n k a.start wy]
        apply Orchard.Live.interp r.sound hk hn hu
        rw [← g.later.z_add_n _ g.start wd]
        exact hv
      exact step.call (h₁.pays _ _ rfl hu bt _ hω)
        (h₂.pays _ _ (fee _) bt hv _ hω) (r.lengths a.finish bt hω)

def Due (q : Annual s p O H) (detect : Prop) (j : H) (b : O.Fee)
    (x : Button M Y) :=
  q.Earns x j b ∧ (detect → q.Detects x j b)

def Sends (q : Annual s p O H) (exactly : Prop) (x y : Button M Y) :=
  (exactly → y = x) ∧ (¬exactly → q.Beats x y)

def Wish (q : Annual s p O H) (exactly detect : Prop)
    (j : H) (b : O.Fee) (x : Button M Y) :=
  ∃ y, q.Sends exactly x y ∧ q.Due detect j b y

structure Granted (q : Annual s p O H) (exactly detect : Prop)
    (j : H) (b : O.Fee) (w : Qty) (k : ℕ) (x : Button M Y) : Prop where
  width : HasWidth s.U s.F Y (k • w)
  raises : ∃ y, q.Sends exactly x y ∧ q.Runs detect j b k y

variable {exactly : Prop}

lemma Wish.grants (so : O.Sound) (s₀ : q.Wish exactly detect j b x)
    (hw : HasWidth s.U s.F Y w) :
    q.Granted exactly detect j b w 1 x := by
  obtain ⟨x',d,e,h⟩ := s₀
  exact ⟨by simpa using hw,x',d,e.runs so h⟩

lemma Sends.join {x' y'}
    (hx : q.Sends exactly x x') (hy : q.Sends exactly y y') (t : joins s x y z) :
    ∃ z', q.Sends exactly z z' ∧ joins s x' y' z' := by
  by_cases h : exactly
  · rw [hx.1 h, hy.1 h]
    exact ⟨_, ⟨fun _ => rfl, (· h |>.elim)⟩, t⟩
  · let z' : Button M D :=
      fun i => Spigot.twine ((M.book i).mul _ _ _) (x' i) (y' i)
    refine ⟨z', ⟨fun e => (h e).elim,fun _ => ?_⟩, Eventually.of_forall fun _ => rfl⟩
    filter_upwards [hx.2 h,hy.2 h,t] with _ h₁ h₂ e
    rw [e]
    exact h₁.twine _ h₂

lemma Granted.join (r : q.Ready) (l : Lax s) (hw : 0 ≤ w) (hk : 0 < k) (hn : 0 < n)
    (d : Cat s Y Z D) (t : joins s x y z)
    (hx : q.Granted exactly detect j b w k x)
    (hy : q.Granted exactly detect j b w n y) :
    q.Granted exactly detect j b w (k+n) z := by
  have wd := d.add hx.width hy.width
  rw [← add_nsmul] at wd
  obtain ⟨x', d₁, h₁⟩ := hx.raises
  obtain ⟨y', d₂, h₂⟩ := hy.raises
  obtain ⟨z',dz,t'⟩ := d₁.join d₂ t
  exact ⟨wd,z',dz,h₁.join r l hw hk hn h₂ d t' hx.width wd⟩

lemma Granted.wish (hx : q.Granted exactly detect j b w k x) (hs : q.Spans j k) :
    q.Wish exactly detect (k • j) (k • b) x := by
  obtain ⟨_,e,h⟩ := hx.raises
  exact ⟨_,e,h.submit hs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

/-!
# Fixed-length string theorem

Through a station. Includes vouchers when atomic motions can be perturbed.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I}
variable {σ H : Type} [AddCommGroup H] {p : Lamps M} {O : Orchard σ}
variable {q : Annual s p O H} {j : H} {b : O.Fee} {w : Qty} {exactly detect : Prop}
variable {Y Z : I → Tokens} {g : Permit M} {n : ℕ} {x : Button M Y}

lemma Bits.mono {P P' : ∀ A, Button M A → Prop}
    (h : Bits s g Y P) (t : ∀ A a, P A a → P' A a) :
    Bits s g Y P' := fun A a k => t _ _ (h A a k)

lemma Bits.sub {P : ∀ A, Button M A → Prop}
    (h : Bits s g Y P) (t : ∀ᶠ i in s.U.f, Z i ⊆ Y i) :
    Bits s g Z P := by
  intro A a k
  apply h
  filter_upwards [k,t] with _ h t using ⟨h.1.trans t,h.2⟩

lemma Twist.pos (h : Twist s g n x) : 0 < n := by
  obtain ⟨_,e⟩ := h.exists
  exact e.pos

private theorem peel {i m A a}
    (h : (M.book i).Twisted (g i) m A a) :
    m = 1 ∧ g i A a ∨
      ∃ k : Fin m, 0 < k.val ∧
        ∃ B C b c, CatWords B C A ∧
          (M.book i).Twisted (g i) k.val B b ∧
          (M.book i).Twisted (g i) (m-k.val) C c ∧
          a = Spigot.twine ((M.book i).mul B C A) b c := by
  cases h with
  | atom h => exact .inl ⟨rfl,h⟩
  | @pair B C _ k m b c e l r =>
    have mk := l.pos
    have mn := r.pos
    exact .inr ⟨⟨k,by omega⟩,mk,B,C,b,c,e,l,
      by dsimp; rwa [Nat.add_sub_cancel_left], rfl⟩

private theorem finite_peel {ι : Type} [Finite ι] (U : UFrame I) {P : I → ι → Prop}
    (h : ∀ᶠ i in U.f, ∃ j, P i j) : ∃ j, ∀ᶠ i in U.f, P i j := by
  by_contra hn
  have : ∀ᶠ i in U.f, ∀ j, ¬ P i j := eventually_all.mpr
    (fun j => Ultrafilter.eventually_not.mpr (not_exists.mp hn j))
  obtain ⟨i,⟨j,hj⟩,t⟩ := (h.and this).exists
  exact t j hj

lemma Twist.peels (h : Twist s g n x) :
    n = 1 ∧ (∀ᶠ i in s.U.f, g i (Y i) (x i)) ∨
      ∃ k l, 0 < k ∧ 0 < l ∧ n = k+l ∧
        ∃ B C b c, Cat s B C Y ∧ Twist s g k b ∧ Twist s g l c ∧
          joins s (Y := B) (Z := C) b c x := by
  let : ∀ (N : Ac.{0}) [Tensor N] (Y : N), Nonempty (Spigot Y) :=
    fun N _ Y => ⟨⟨Y,0⟩⟩
  rcases Ultrafilter.eventually_or.mp (h.mono fun _ hi => peel hi) with a|b
  · exact .inl ⟨a.exists.choose_spec.1,a.mono fun _ h => h.2⟩
  obtain ⟨k,b⟩ := finite_peel s.U b
  refine .inr ⟨k.val,n-k.val,b.exists.choose_spec.1,by omega,by omega,?_⟩
  obtain ⟨B,b⟩ := s.U.eventually_exists.mp (b.mono fun _ h => h.2)
  obtain ⟨C,b⟩ := s.U.eventually_exists.mp b
  obtain ⟨x,b⟩ := s.U.eventually_exists.mp b
  obtain ⟨y,b⟩ := s.U.eventually_exists.mp b
  exact ⟨B,C,x,y,b.mono fun _ h => h.1,
    b.mono fun _ h => h.2.1,b.mono fun _ h => h.2.2.1,b.mono fun _ h => h.2.2.2⟩

lemma Twist.grants (r : q.Ready) (l : Lax s) (hw : 0 ≤ w)
    (h : Twist s g n x)
    (width : Bits s g Y fun Z _ => HasWidth s.U s.F Z w)
    (say : Bits s g Y fun _ a => q.Wish exactly detect j b a) :
    q.Granted exactly detect j b w n x := by
  induction n using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    rcases h.peels with ⟨rfl,e1⟩ | ⟨k,m,hk,hm,rfl,B,C,b',c,d,h₁,h₂,t⟩
    · have hz : ∀ᶠ i in s.U.f, Y i ⊆ Y i ∧ g i (Y i) (x i) :=
        e1.mono fun _ h => ⟨by rfl,h⟩
      exact (say _ _ hz).grants r.sound (width _ _ hz)
    · exact Granted.join r l hw hk hm d t
        (ih _ (by omega) h₁ (width.sub d.left) (say.sub d.left))
        (ih _ (by omega) h₂ (width.sub d.right) (say.sub d.right))

namespace Braided
variable (r : q.Ready) (l : Lax s) (h : q.Braided g w j n x)
include r l h

lemma wish
    (say : Bits s g Y fun _ a => q.Wish exactly detect j b a) :
    q.Wish exactly detect (n • j) (n • b) x :=
  (h.twist.grants r l h.nonneg (h.steps.mono fun _ _ h => h.1) say).wish h.spans

lemma due
    (say : Bits s g Y fun _ a => q.Due detect j b a) :
    q.Due detect (n • j) (n • b) x := by
  obtain ⟨y,d,e⟩ := wish (exactly := True) (detect := detect) (b := b) r l h
    (say.mono fun _ _ a => ⟨_, ⟨fun _ => rfl, fun hn => (hn trivial).elim⟩, a⟩)
  rwa [← d.1 trivial]

lemma earns
    (say : Bits s g Y fun _ a => q.Earns a j b) :
    q.Earns x (n • j) (n • b) :=
  (due (detect := False) r l h (say.mono fun _ _ a => ⟨a,False.elim⟩)).1

lemma detects
    (say : Bits s g Y fun _ a => q.Earns a j b ∧ q.Detects a j b) :
    q.Detects x (n • j) (n • b) :=
  (due (detect := True) r l h (say.mono fun _ _ a => ⟨a.1,fun _ => a.2⟩)).2 trivial

variable {ρ : Type} {P : Orchard ρ} {R : P.Road O} {d : ρ → ℝ} {a : P.Fee}

omit r l h in
private theorem piece (so : P.Sound) (hn : 0 < n)
    {e : P.Fee} (he : P.Live (n • d) e) (le : n • a ≤ e) :
    ∃ c, P.Live d c ∧ a ≤ c ∧ n • c = e := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have act := he.smul so (inv_pos.mpr hn')
  rw [← Nat.cast_smul_eq_nsmul ℝ n d, inv_smul_smul₀ hn'.ne'] at act
  refine ⟨_,act,fun i => ?_,?_⟩
  · have le' := le i
    rw [Pi.smul_apply, nsmul_eq_mul] at le'
    exact (le_inv_mul_iff₀ hn').mpr le'
  · rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ hn'.ne']

lemma voucher (so : P.Sound)
    (say : Bits s g Y fun _ z => q.Voucher z R j d a) :
    q.Voucher x R (n • j) (n • d) (n • a) where
  earns := by
    rw [map_nsmul]
    exact earns r l h (say.mono fun _ _ v => v.earns)
  raises := by
    intro e he le
    obtain ⟨c,hc,hac,rfl⟩ := piece so h.twist.pos he le
    rw [map_nsmul]
    have raised : q.Wish False False (n • j) (n • R.pull c) x := by
      apply wish r l h
      refine say.mono ?_
      intro _ _ v
      obtain ⟨_,b₁,b₂⟩ := v.raises c hc hac
      exact ⟨_,⟨False.elim,fun _ => b₁⟩,b₂,False.elim⟩
    obtain ⟨_,t,v⟩ := raised
    exact ⟨_,t.2 id,v.1⟩

lemma license (so : P.Sound)
    (say : Bits s g Y fun _ z => q.License z R j d a) :
    q.License x R (n • j) (n • d) (n • a) where
  earns := by
    rw [map_nsmul]
    exact earns r l h (say.mono fun _ _ v => v.earns)
  detects := by
    rw [map_nsmul]
    exact detects r l h (say.mono fun _ _ v => ⟨v.earns,v.detects⟩)
  raises := by
    intro e he le
    obtain ⟨c,hc,hac,rfl⟩ := piece so h.twist.pos he le
    rw [map_nsmul]
    have raised : q.Wish False True (n • j) (n • R.pull c) x := by
      apply wish r l h
      refine say.mono ?_
      intro _ _ v
      obtain ⟨_,b₁,b₂,b₃⟩ := v.raises c hc hac
      exact ⟨_,⟨False.elim,fun _ => b₁⟩,b₂,fun _ => b₃⟩
    obtain ⟨_,t,v⟩ := raised
    exact ⟨_,t.2 id,v.1,v.2 trivial⟩

/-- Fixed number of atomic motion increments. -/
theorem twines : q.Twines g j n x where
  earn _ := earns r l h
  detects _ := detects r l h
  voucher _ so _ _ := voucher r l h so
  license _ so _ _ := license r l h so

end Braided

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
