module

public import OAI.NumberTheory.RankCircuits.Aero.Sector
public import OAI.NumberTheory.RankCircuits.Bose.Motion

/-! # Transport coupons -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open WireGeometry
variable {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  {U : Finset T → ℝ}


/-- A price extension and a fraction. -/
structure Window (p : Price W v) (t : ℝ) (T : Type) where
  U : Finset T → ℝ
  q : Price U v
  inc : S → T
  extends_price : q.Extends inc p
  frac : t ∈ Set.Icc 0 1

variable {p : Price W v} {t : ℝ} (w : Window p t T)

structure Lane where
  left : S
  right : S
  mid : T
  fits : Between w.q.d (w.inc left) (w.inc right) mid t

variable {A B : Type}

/-- A device with three scores. -/
structure Truck (A : Type) where
  X : Type
  lay : Layout (Lane w) X
  few : lay.supp.Finite
  val : X → A
  l : X → ℝ
  r : X → ℝ
  m : X → ℝ
  ls : lay.IsScore l
  rs : lay.IsScore r
  ms : lay.IsScore m
  bound (x) : m x ≤ (1-t)*l x + t*r x

variable {w}

abbrev send (f : S → T) (d : Device S A) : Device T A :=
  ⟨d.X,d.loc.map f,d.w,d.isScore.map _,d.val⟩

abbrev Truck.L (d : Truck w A) : Device S A :=
  ⟨d.X,d.lay.map Lane.left,d.l,d.ls.map _,d.val⟩

abbrev Truck.R (d : Truck w A) : Device S A :=
  ⟨d.X,d.lay.map Lane.right,d.r,d.rs.map _,d.val⟩

abbrev Truck.M (d : Truck w A) : Device T A :=
  ⟨d.X,d.lay.map Lane.mid,d.m,d.ms.map _,d.val⟩


abbrev Truck.prod [Mul A] (d e : Truck w A) : Truck w A where
  X := d.X × e.X
  lay := d.lay.prod e.lay
  few := (d.few.union e.few).subset (Layout.supp_prod ..)
  val p := d.val p.1 * e.val p.2
  l p := d.l p.1 + e.l p.2
  r p := d.r p.1 + e.r p.2
  m p := d.m p.1 + e.m p.2
  ls := d.ls.prod e.ls
  rs := d.rs.prod e.rs
  ms := d.ms.prod e.ms
  bound x := by
    rw [mul_add,mul_add,add_add_add_comm]
    exact add_le_add (d.bound _) (e.bound _)

variable [CommRing A] [Algebra K A]

/-- Assets coupled for a convexity estimate by a truck; middle owed via
the extension. -/
def Convoy (w : Window p t T) (x y z : Asset (sectorMarket p) A) (fee : ℝ) : Prop :=
  ∃ (d : Truck w A) (b : Device S A), b.loc.supp.Finite ∧
    x = mint _ d.L ∧ y = mint _ d.R ∧ z = mint _ b ∧
    mint (sectorMarket w.q) (send w.inc b) ≤ mint _ d.M + coin fee

variable {x y z : Asset (sectorMarket p) A} {c : ℝ}

lemma Convoy.issue [CommRing B] [Algebra K B] (h : Convoy w x y z c) (f : A →ₐ[K] B) :
    Convoy w (issue f x) (issue f y) (issue f z) c := by
  obtain ⟨d,b,g,rfl,rfl,rfl,h⟩ := h
  refine ⟨{d with val := f ∘ d.val}, b.map f,g,
    issue_mint ..,issue_mint ..,issue_mint ..,?_⟩
  simpa using! (Aero.issue f).monotone' h


omit [CommRing A] [Algebra K A] in
lemma dev_congr {X : Type} {l l' : Layout S X} (he : l = l') {w : X → ℝ} {h h'} {f : X → A} :
    (⟨X,l,w,h,f⟩ : Device S A) = ⟨X,l',w,h',f⟩ := by cases he; rfl

lemma Convoy.add {x' y' z' : Asset (sectorMarket p) A} {c'}
    (h : Convoy w x y z c) (h' : Convoy w x' y' z' c') :
    Convoy w (x+x') (y+y') (z+z') (c+c') := by
  obtain ⟨d,b,g,rfl,rfl,rfl,h⟩ := h
  obtain ⟨e,b',g',rfl,rfl,rfl,h'⟩ := h'
  simp only [← mint_prod]
  refine ⟨d.prod e,b.prod b',(g.union g').subset (Layout.supp_prod ..),?_,?_,rfl,?_⟩
  · exact congrArg _ (dev_congr (Layout.map_prod ..).symm)
  · exact congrArg _ (dev_congr (Layout.map_prod ..).symm)
  rw [show (d.prod e).M = d.M.prod e.M from dev_congr (Layout.map_prod ..),
    show send w.inc (b.prod b') = (send w.inc b).prod (send w.inc b') from
      dev_congr (Layout.map_prod ..), mint_prod,mint_prod,map_add,
    add_add_add_comm (mint _ d.M)]
  exact add_le_add h h'

lemma Convoy.weaken (h : Convoy w x y z c) {e} (he : c ≤ e) : Convoy w x y z e :=
  let ⟨d,b,g,l,r,m,h⟩ := h
  ⟨d,b,g,l,r,m,h.trans (add_le_add le_rfl (coin_mono he))⟩


lemma Convoy.charge_le (h : Convoy w x y z c) (f : A →ₗ[K] K) :
    charge f z ≤ ↑(1-t)*charge f x + t*charge f y + c := by
  obtain ⟨d,b,g,rfl,rfl,rfl,h⟩ := h
  have u := (Aero.charge f).monotone h
  rw [charge_coin, charge_mint,charge_mint] at u
  rw [charge_mint,charge_mint,charge_mint]
  change w.q.sector (b.loc.map w.inc) b.w _ ≤ _ at u
  rw [Price.Extends.sector w.extends_price g b.isScore] at u
  refine u.trans (add_le_add ?_ le_rfl)
  have e (r : Lane w → S) (s) (hs : d.lay.IsScore s) :
      w.q.sector (d.lay.map (w.inc ∘ r)) s (f ∘ d.val) =
        p.sector (d.lay.map r) s (f ∘ d.val) := by
    rw [Layout.map_comp]
    exact Price.Extends.sector w.extends_price (by rw [Layout.supp_map]; exact d.few.image _) (hs.map _) _
  have hh := w.q.sector_between d.few d.ls d.rs (T:=f ∘ d.val) w.frac
    (w.inc ∘ Lane.left) (w.inc ∘ Lane.right) Lane.mid (fun i => i.fits)
    (fun x _ => d.bound x)
  rw [e _ _ d.ls,e _ _ d.rs] at hh
  exact hh


lemma Convoy.le (h : Convoy w x y z c) (f : A →ₗ[K] K)
    {a b : ℝ} (ha : charge f x ≤ a) (hb : charge f y ≤ b) :
    charge f z ≤ ↑((1-t)*a + t*b + c) := by
  apply (h.charge_le f).trans
  rw [EReal.coe_add,EReal.coe_add,EReal.coe_mul,EReal.coe_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (EReal.coe_nonneg.mpr (sub_nonneg.mpr w.frac.2)))
    (mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr w.frac.1))) le_rfl


private lemma layunit {l l' : Layout S Unit} : l = l' := by
  ext; constructor <;> exact fun _ => Layout.refl ..

lemma convoy_coin (a b c : ℝ) :
    Convoy w (coin (A:=A) a) (coin b) (coin c) (c - ((1-t)*a+t*b)) := by
  let d := (1-t)*a+t*b
  let g : Truck w A :=
    ⟨Unit, .subsingle _ _, Layout.finite_supp _, fun _ => 1,
      fun _ => 0+a, fun _ => 0+b, fun _ => 0+d,
      .const _ _, .const _ _, .const _ _, by simp [d]⟩
  refine ⟨g,(Device.pure 1).bonus c, Layout.finite_supp _,
    congrArg (mint _) (dev_congr layunit),
    congrArg (mint _) (dev_congr layunit),rfl,?_⟩
  rw [show g.M = (Device.pure 1).bonus d from dev_congr layunit,
    show send w.inc ((Device.pure (1:A)).bonus c) = (Device.pure 1).bonus c from dev_congr layunit]
  change coin c ≤ coin d + coin (A:=A) (P:=sectorMarket w.q) (c-d)
  rw [← map_add,add_sub_cancel]


lemma convoy_coin_refl (a : ℝ) : Convoy w (coin (A:=A) a) (coin a) (coin a) 0 :=
  (convoy_coin a a a).weaken (le_of_eq (by ring))

lemma convoy_zero : Convoy w (0 : Asset _ A) 0 0 0 := by simpa using convoy_coin_refl (w:=w) (A:=A) 0

lemma Convoy.plus {x' y' z' : Asset (sectorMarket p) A}
    (h : Convoy w x y z 0) (h' : Convoy w x' y' z' 0) :
    Convoy w (x+x') (y+y') (z+z') 0 := by simpa using h.add h'

lemma convoy_sum {I : Type*} {s : Finset I} {f g k : I → Asset (sectorMarket p) A}
    (h : ∀ i ∈ s, Convoy w (f i) (g i) (k i) 0) :
    Convoy w (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, k i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact convoy_zero
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.plus (ih h.2)


def Window.Paths (w : Window p t T) (l r m : S) :=
  Between w.q.d (w.inc l) (w.inc r) (w.inc m) t

lemma Window.paths_refl (w : Window p t T) (s : S) : w.Paths s s s := by
  simp [Paths, Between]

open Chip

lemma convoy_port (z : A) {l r m : Pair S} (hs : w.Paths l.site r.site m.site)
    (h : m.score ≤ (1-t)*l.score + t*r.score) :
    Convoy w (port p l z) (port p r z) (port p m z) 0 := by
  let s : Lane w := ⟨_,_,_,hs⟩
  let g : Truck w A :=
    ⟨ℕ, .atom s _, (Set.finite_singleton _).subset (Layout.supp_atom ..),
      fun i => z ^ i,
      fun i => l.score*i, fun i => r.score*i, fun i => m.score*i,
      Layout.isScore_atom .., Layout.isScore_atom .., Layout.isScore_atom ..,
      fun i => by rw [← mul_assoc, ← mul_assoc, ← add_mul]
                  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)⟩
  refine ⟨g, tap m.site m.score z, (Set.finite_singleton _).subset (Layout.supp_atom ..),
    congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
    congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
    rfl, ?_⟩
  rw [map_zero,add_zero]
  exact le_of_eq (congrArg (mint _) (dev_congr (by rw [Layout.map_atom,Layout.map_atom])))

lemma convoy_port_refl (z : A) (u : Pair S) :
    Convoy w (port p u z) (port p u z) (port p u z) 0 :=
  convoy_port z (w.paths_refl _) (le_of_eq (by ring))


lemma convoy_stamp {α B : Type} [Finite α] [Nonempty α]
    (s : Lane w) (f : α → B) (m : S) :
    Convoy w (stamp _ s.left f) (stamp _ s.right f) (stamp _ m f)
      (w.q.d s.mid (w.inc m) * Real.log (Nat.card (Set.range f))) := by
  let X := Set.range f
  let v (x : X) (a : α) : K := @ite K (Set.rangeFactorization f a = x) (Classical.propDecidable _) 1 0
  let g : Truck w (α → K) :=
    ⟨X, .atom s _, (Set.finite_singleton _).subset (Layout.supp_atom ..),
      v,fun _ => 0,fun _ => 0, fun _ => 0,.const _ _,.const _ _,.const _ _, by simp⟩
  refine ⟨g,Device.atom m (fun _ => 0) v,
    (Set.finite_singleton _).subset (Layout.supp_atom ..),
    congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
    congrArg (mint _) (dev_congr (by rw [Layout.map_atom])), rfl,?_⟩
  rw [show send w.inc (Device.atom m (fun _ => 0) v) =
    Device.atom (w.inc m) (fun _ => 0) v from dev_congr (by rw [Layout.map_atom]),
    show g.M = Device.atom s.mid (fun _ => 0) v from dev_congr (by rw [Layout.map_atom])]
  have h := stamp_move (P:=sectorMarket w.q) s.mid (w.inc m) f
  rw [QPrice.dist,sector_width _ (by simp)] at h
  exact h
