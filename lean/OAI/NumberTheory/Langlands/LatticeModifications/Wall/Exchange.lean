module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vein
public import OAI.NumberTheory.Langlands.AG.API

/-!
# Redeeming joint arc inspections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space
section

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}
  {A : Type*} [Fintype A] {β : A → Type*} [∀ a, PartialOrder (β a)]
  {B I : Type*} [LinearOrder I] {m : VeinMix X.special.gd A β B I}
  {l : Lace X.special.gd B I}

lemma VeinMix.Agrees.mem_stratum (h : m.Agrees l)
    (i : I) (p : X.special.space.Pt) :
    p ∈ l.stratum i ↔ m.idx p = i := by
  simp only [Lace.stratum, h.band, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact le_antisymm (not_lt.mp fun hi => h₂ _ hi le_rfl) h₁
  · rintro rfl
    exact ⟨le_rfl, fun _ => not_le.mpr⟩

namespace Bean

variable {w : Bean X.param.Touch B I}
  {q : Inspection X.space} {D : ℝ}

/-- Redeem via a pointed inspection. The hypothesis checks the desired test
on any nearby arc of the inspection landing over the special fibre. `K ≥ 1`
pays for depth lost in comparing frames. -/
lemma Exact.redeems (h : w.Exact l q D) (hl : m.Agrees l) (hm : m.Valid)
    (z : X.param.Touch) (hz : IsAlgClosed z.A.K)
    (a : q.space z.A.R) (ha : q.over.app a = z.x)
    {K : ℝ} (hk : 1 ≤ K) {test : I → (A → ℝ) → ℝ → Prop}
    (ht : ∀ d, 0 < d → ∀ b, q.Near z.A (K*d) a b →
      ∀ p, X.spIncl.app p = q.over.app b →
        test (m.idx (point p ⊥)) (fun i => (m.vein i).pay z.A p) d) :
    w.Redeems m.coeff (D*K) z test := by
  intro n d hd hr hx
  have hd' := le_mul_of_one_le_left hd.le hk
  obtain ⟨b,hb,p,hp,hi,hpx⟩ := h z hz a ha (K*d) (hd.trans_le hd') n
    ((mul_assoc _ _ _).symm.le.trans hr) (fun i => (hx i).trans hd')
  have hi' := (hl.mem_stratum ..).mp hi
  have hh := ht d hd b hb _ hp
  rw [hi'] at hh
  exact ⟨_, fun i => (hm.vein i).pay_nonneg ..,
    fun c => (hpx c).trans (hl.price _ _ _ _ hi'), hh⟩

end Bean

end

namespace Spool
variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}
  {A : Type} [Fintype A] {β : A → Type} [∀ a, PartialOrder (β a)]

/-- Geometric manufacture: an inspection capable of supplying every test. -/
structure Reel (X : Farm O) (A : Type) (β : A → Type) [∀ a, PartialOrder (β a)] where
  vein (a : A) : Vein X.special.gd (β a)
  inspect : Inspection X.space
  K : ℝ

namespace Reel

variable (r : Reel X A β)

def song (x : X.special.space.Pt) (a) := (r.vein a).sig x

def spin : Spool X A β where
  songs := Set.range r.song
  horiz a := (r.vein a).horiz
  asks z test := IsAlgClosed z.A.K ∧
    ∃ x : r.inspect.space z.A.R, r.inspect.over.app x = z.x ∧
      ∀ d, 0 < d → ∀ y, r.inspect.Near z.A (r.K*d) x y →
        ∀ p, X.spIncl.app p = r.inspect.over.app y →
          test (r.song (point p ⊥)) (fun a => (r.vein a).pay z.A p) d

lemma valid_spin (law : VeinMixLaw)
    (hX : Charted X.special.space) (hY : Charted X.special.gd.arr)
    (h : ∀ a, (r.vein a).Valid) (hk : 1 ≤ r.K) : r.spin.Valid where
  mono := by
    rintro z t t' ⟨hz,x,hx,h⟩ h'
    exact ⟨hz,x,hx, fun d hd y hy p hp =>
      h' _ (Set.mem_range_self ..) _ _ hd (h d hd y hy p hp)⟩
  finite := by
    change (Set.range r.song).Finite
    refine (Set.Finite.pi' (fun a => (h a).finite)).subset ?_
    rintro _ ⟨x,rfl⟩ a
    exact Set.mem_range_self ..
  nonempty _ := Set.range_nonempty _
  weave {B I} _ π χ range refl pos rat := by
    change Set.range π = Set.range r.song at range
    choose idx e using (fun x => (Set.mem_range.mp (range.symm ▸ Set.mem_range_self (f := r.song) x)))
    let m : VeinMix X.special.gd A β B I := ⟨r.vein, idx, χ⟩
    have hm : m.Valid := by
      refine ⟨h,pos,rat,fun i => ?_,fun {x y} hxy => ?_,fun {x y} exy => ?_⟩
      · obtain ⟨x,hx⟩ := Set.mem_range.mp (range ▸ Set.mem_range_self (f := π) i)
        exact ⟨x, le_antisymm (refl _ _ ((e x).trans hx).ge) (refl _ _ ((e x).trans hx).le)⟩
      · exact refl (idx y) (idx x) ((e x).le.trans (le_trans hxy (e y).ge))
      · exact congrFun ((e x).symm.trans ((congrArg π exy).trans (e y)))
    obtain ⟨l,hl,hm'⟩ := law hX hY hm
    refine ⟨l,hl,hm'.horiz, ?_⟩
    intro w hw
    obtain ⟨D,hD,he⟩ := hw.exact r.inspect
    refine ⟨D*r.K, mul_pos hD (lt_of_lt_of_le one_pos hk), ?_⟩
    rintro z test ⟨hz,x,hx,h'⟩
    refine he.redeems hm' hm z hz x hx hk ?_
    intro d hd y hy p hp
    change test (π (idx _)) _ _
    rw [e]
    exact h' d hd y hy p hp

end Reel
end Spool

/-! ### Per-atom inspections -/

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}

namespace Spool
open _root_.CategoryTheory

structure Gauge (X : Farm O) where
  q : Inspection X.space
  cost : ℝ
  bound : 1 ≤ cost

namespace Gauge

/-- Test available at a given cost, using the designated chart. -/
def sells (g : Gauge X) (z : X.param.Touch) (t : X.special.space z.A.R → ℝ → Prop) : Prop :=
  ∃ x : g.q.space z.A.R, g.q.over.app x = z.x ∧
    ∀ d, 0 < d → ∀ y, g.q.Near z.A (g.cost*d) x y →
      ∀ p, X.spIncl.app p = g.q.over.app y → t p d

variable {g g' : Gauge X} {z : X.param.Touch} {t t' : X.special.space z.A.R → ℝ → Prop}

lemma sells.mono (h : g.sells z t) (ht : ∀ x d, 0 < d → t x d → t' x d) : g.sells z t' := by
  obtain ⟨x,e,h⟩ := h
  exact ⟨x,e,fun d hd y hy p hp => ht _ _ hd (h d hd y hy p hp)⟩

variable [ChartedAPI R.k]

private def pair (ch : Charted X.space) (g g' : Gauge X) : Gauge X where
  cost := max g.cost g'.cost
  bound := le_max_of_le_left g.bound
  q := {
    space := pb g.q.over g'.q.over
    over := pb.fst .. ≫ g.q.over
    charted := g.q.charted.pb g'.q.charted ch _ _
    ι := g.q.ι ⊕ g'.q.ι
    finite := by have := g.q.finite; have := g'.q.finite; infer_instance
    coord i _ x := Sum.elim (g.q.coord · x.val.1) (g'.q.coord · x.val.2) i
    map := by
      rintro (i|i) A B f x
      · exact g.q.map i f x.val.1
      · exact g'.q.map i f x.val.2 }

private lemma sells_pair (ch : Charted X.space) (h : g.sells z t) (h' : g'.sells z t') :
    (pair ch g g').sells z (fun x d => t x d ∧ t' x d) := by
  obtain ⟨x,e,h⟩ := h
  obtain ⟨x',e',h'⟩ := h'
  refine ⟨⟨(x,x'),e.trans e'.symm⟩,e,?_⟩
  intro d hd y hy p hp
  constructor
  · refine h d hd y.val.1 ⟨fun i => ?_,?_⟩ _ hp
    · have le : g.cost*d ≤ (pair ch g g').cost*d :=
        mul_le_mul_of_nonneg_right (le_max_left ..) hd.le
      exact (hy.1 (.inl i)).imp_right le.trans
    · exact fun φ hφ => congrArg (·.val.1) (hy.2 φ hφ)
  · refine h' d hd y.val.2 ⟨fun i => ?_,?_⟩ _ (hp.trans y.prop)
    · have le : g'.cost*d ≤ (pair ch g g').cost*d :=
        mul_le_mul_of_nonneg_right (le_max_right ..) hd.le
      exact (hy.1 (.inr i)).imp_right le.trans
    · exact fun φ hφ => congrArg (·.val.2) (hy.2 φ hφ)

lemma joint {A : Type*} [Fintype A] (ch : Charted X.space) (gs : A → Gauge X) :
    ∃ g : Gauge X, ∀ z (t : A → _), (∀ a, (gs a).sells z (t a)) →
      g.sells z (fun p d => ∀ a, t a p d) := by
  classical
  have H (s : Finset A) : ∃ g : Gauge X, ∀ z (t : A → _), (∀ a, (gs a).sells z (t a)) →
      g.sells z (fun p d => ∀ a ∈ s, t a p d) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⟨⟨_,𝟙 _,ch,Empty,inferInstance,Empty.elim,by rintro ⟨⟩⟩,1,le_rfl⟩,?_⟩
      intro z t _
      exact ⟨z.x,rfl,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨pair ch (gs a) g,?_⟩
      intro z t ht
      exact (sells_pair ch (ht a) (hg _ _ ht)).mono (by simp)
  simpa using H Finset.univ

end Gauge

/-- Manufacture a spool one atom at a time. -/
structure Thread (X : Farm O) (β : Type) [PartialOrder β] where
  vein : Vein X.special.gd β
  valid : vein.Valid
  probe : Gauge X

def Thread.offers {β : Type} [PartialOrder β]
    (t : Thread X β) (z : X.param.Touch) (test : β → ℝ → ℝ → Prop) : Prop :=
  t.probe.sells z (fun p => test (t.vein.sig (point p ⊥)) (t.vein.pay z.A p))

lemma thread [ChartedAPI R.k] (law : VeinMixLaw)
    {A : Type} [Fintype A] {β : A → Type} [∀ a, PartialOrder (β a)]
    (ch : Charted X.space) (ch' : Charted X.special.space) (cha : Charted X.special.gd.arr)
    (t : ∀ a, Thread X (β a)) :
    ∃ s : Spool X A β, s.Valid ∧ s.horiz = (fun a => (t a).vein.horiz) ∧
      s.songs = Set.range (fun x a => (t a).vein.sig x) ∧
      ∀ z : X.param.Touch, IsAlgClosed z.A.K → ∀ test : ∀ a, β a → ℝ → ℝ → Prop,
        (∀ a, (t a).offers z (test a)) →
        s.asks z (fun y f d => ∀ a, test a (y a) (f a) d) := by
  obtain ⟨g,hg⟩ := Gauge.joint ch (fun a => (t a).probe)
  let r : Reel X A β := ⟨fun a => (t a).vein,g.q,g.cost⟩
  exact ⟨_,r.valid_spin law ch' cha (fun a => (t a).valid) g.bound,rfl,rfl,
    fun z hz test ht => ⟨hz,hg z _ ht⟩⟩

end Spool
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
