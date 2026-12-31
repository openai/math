module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.LensMat

/-!
# Strips of matched packets

A band is a large set on which we can provide matching data.
A strip is an identification of two batches' packets over this band.
Then for two strips we can trade matrices. All of this is compatible
with multiplying packets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
open PIT Filter

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable (P : Projector x y b)

/-- Rows at which we provide data. -/
structure Band where
  atRow : I → Prop
  good (i : I) : atRow i → P.scope.good i
  large : ∀ᶠ i in x.U.f, atRow i

variable {P} (u : P.Band)

abbrev Band.foot (i) (h : u.atRow i) := P.scope.foot i (u.good i h)

/-- Comparing batches along a projector. -/
structure Strip (p : Batch x.M.N) (p' : Batch y.M.N) where
  pkt (i : I) (h : u.atRow i) : (u.foot i h).lens.Pkt Grade
  left (i h) : (pkt i h).left = p i
  right (i h) : ∀ᶠ j in (b.over i).f, (pkt i h).right j = p' j

namespace Strip

variable {u}

variable {p q r : Batch x.M.N} {p' q' r' : Batch y.M.N}
variable (s : Strip u p p') (t : Strip u q q') (w : Strip u r r')

/-- Match of matrices. -/
def Trades (f : MX x.M p q) (g : MX y.M p' q') : Prop :=
  ∀ᶠ i in x.U.f, ∀ h : u.atRow i, ∃ a c,
    (u.foot i h).grade.MatRel (s.pkt i h) (t.pkt i h) a c ∧
    a ≍ f.val i (x.v.mask i) ∧
    ∀ᶠ j in (b.over i).f, c j ≍ g.val j (y.v.mask j)

/-- Match with denominator. -/
def Tolls (f : MX x.M p q) (k : MX y.M p' p') (g : MX y.M p' q') : Prop :=
  ∀ᶠ i in x.U.f, ∀ h : u.atRow i, ∃ a c d,
    ∃ (m : ∀ j, Mat (y.M.R j) (y.M.bench j).A ((s.pkt i h).right j) ((s.pkt i h).right j)),
    (u.foot i h).grade.MatSail (s.pkt i h) (t.pkt i h) a d c ∧
    (∀ j, (m j).Shank (d j)) ∧
    a ≍ f.val i (x.v.mask i) ∧
    (∀ᶠ j in (b.over i).f, m j ≍ k.val j (y.v.mask j)) ∧
    (∀ᶠ j in (b.over i).f, c j ≍ g.val j (y.v.mask j))

@[instance_reducible]
def mul : Strip u (p.mul q) (p'.mul q') where
  pkt i h := (s.pkt i h).mul (t.pkt i h)
  left i h := congrArg₂ Pkt.mul (s.left i h) (t.left i h)
  right i h := by
    filter_upwards [s.right i h,t.right i h] with j hs ht
    exact congrArg₂ Pkt.mul hs ht

section heq
variable {B : Bench} {R : Graded B.N Grade}
variable {p₁ p₂ q₁ q₂ r₁ r₂ : Pkt B.N Grade}
variable {a : Mat R B.A p₁ q₁} {c : Mat R B.A p₂ q₂}

omit [Serre.Available] in
private theorem hwl (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂) (h : a ≍ c) :
    a.wl r₁ ≍ c.wl r₂ := by subst hp hq hr h; rfl

omit [Serre.Available] in
private theorem hwr (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂) (h : a ≍ c) :
    a.wr r₁ ≍ c.wr r₂ := by subst hp hq hr h; rfl

end heq

variable {s t}
variable {f : MX x.M p q} {k : MX y.M p' p'} {g : MX y.M p' q'}

theorem Trades.wl (hf : s.Trades t f g) :
    (w.mul s).Trades (w.mul t) (f.wl r) (g.wl r') := by
  filter_upwards [hf] with i hh
  intro h
  obtain ⟨a,c,hr,ha,hc⟩ := hh h
  refine ⟨_,_,hr.wl (w.pkt i h),hwl (s.left i h) (t.left i h) (w.left i h) ha,?_⟩
  filter_upwards [s.right i h,t.right i h,w.right i h,hc] with j hs ht hw h
  exact hwl hs ht hw h

theorem Tolls.wl (hf : s.Tolls t f k g) :
    (w.mul s).Tolls (w.mul t) (f.wl r) (k.wl r') (g.wl r') := by
  filter_upwards [hf] with i hh
  intro h
  obtain ⟨a,c,d,m,hr,hd,ha,hm,hc⟩ := hh h
  refine ⟨_,_,_,fun j => (m j).wl ((w.pkt i h).right j), hr.wl (w.pkt i h),
    fun j => (hd j).wl _, hwl (s.left i h) (t.left i h) (w.left i h) ha,?_,?_⟩
  · filter_upwards [s.right i h,w.right i h,hm] with j hs hw h
    exact hwl hs hs hw h
  · filter_upwards [s.right i h,t.right i h,w.right i h,hc] with j hs ht hw h
    exact hwl hs ht hw h

theorem Trades.wr (hf : s.Trades t f g) :
    (s.mul w).Trades (t.mul w) (f.wr r) (g.wr r') := by
  filter_upwards [hf] with i hh
  intro h
  obtain ⟨a,c,hr,ha,hc⟩ := hh h
  refine ⟨_,_,hr.wr (w.pkt i h),hwr (s.left i h) (t.left i h) (w.left i h) ha,?_⟩
  filter_upwards [s.right i h,t.right i h,w.right i h,hc] with j hs ht hw h
  exact hwr hs ht hw h

theorem Tolls.wr (hf : s.Tolls t f k g) :
    (s.mul w).Tolls (t.mul w) (f.wr r) (k.wr r') (g.wr r') := by
  filter_upwards [hf] with i hh
  intro h
  obtain ⟨a,c,d,m,hr,hd,ha,hm,hc⟩ := hh h
  refine ⟨_,_,_,fun j => (m j).wr ((w.pkt i h).right j), hr.wr (w.pkt i h),
    fun j => (hd j).wr _, hwr (s.left i h) (t.left i h) (w.left i h) ha,?_,?_⟩
  · filter_upwards [s.right i h,w.right i h,hm] with j hs hw h
    exact hwr hs hs hw h
  · filter_upwards [s.right i h,t.right i h,w.right i h,hc] with j hs ht hw h
    exact hwr hs ht hw h

end Strip

variable (c : Grain (fun _ : I => K))

@[instance_reducible]
def Band.seed : Strip u (x.grain c).box (y.grain (rep b.base c)).box where
  pkt i h := .single ((u.foot i h).atom (c.atom i))
  left _ _ := rfl
  right i _ := by
    filter_upwards [b.back i] with j he
    subst i
    rfl

theorem Band.trades_id :
    (u.seed c).Trades (u.seed c) (Shoot.id _ _).mx (Shoot.id _ _).mx := by
  refine Eventually.of_forall fun i h => ?_
  refine ⟨_,_,((u.foot i h).grade.ent_id ((u.foot i h).atom (c.atom i))).single,by rfl,?_⟩
  filter_upwards [b.back i] with j he
  subst i
  rfl

variable {c}

set_option backward.isDefEq.respectTransparency.types false in
theorem Band.tolls_sale {d} {f : x.Arrow c d} (a : P.Sale f) :
    (u.seed c).Tolls (u.seed d) f.shoot.mx a.den.shoot.mx a.num.shoot.mx := by
  filter_upwards [a.sail] with i hi
  intro h
  specialize hi (u.good i h)
  let k := b.slice (fun i j => (y.rod j).peg (c.atom i)) a.peg i
  unfold Foot.Sail at hi
  refine ⟨_,_,_,fun j _ _ => (y.rod j).pure _ (k j),hi.single,?_,by rfl,?_,?_⟩
  · intro j
    exact ⟨fun _ => rfl,by rintro ⟨⟩ ⟨⟩ h; exact (h rfl).elim⟩
  · filter_upwards [b.back i] with j he
    subst i
    simp only [k,UFrame.Branch.slice_base]
    rfl
  · filter_upwards [b.back i] with j he
    subst i
    simp only [UFrame.Branch.slice_base]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
