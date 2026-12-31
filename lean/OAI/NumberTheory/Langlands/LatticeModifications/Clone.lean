module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.Covers
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-! # Deck inclusions and literal clones of seeds -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply Filter

variable {I : Type}

namespace Machine
variable (M : Machine I)

/-- Book choice over fixed bench. -/
abbrev Revision := ∀ i, Graded (M.N i) Grade

/-- Change the book only. -/
@[instance_reducible] def revise (R : M.Revision) : Machine I where
  bench := M.bench
  R := R
  Mask := M.Mask

end Machine

variable {M : Machine I} (R : M.Revision)

def Shoot.clone {a b} (f : Shoot M a b) : Shoot (M.revise R) a b :=
  fun i => (f.val i).clone (R i)

def MX.clone {a b} (f : MX M a b) : MX (M.revise R) a b :=
  fun i j => (f.val i j).clone (R i)

variable {R}

/-- Inheritance of arrow licensing on the common subdeck. -/
def Guard.Inherits (g : Guard M) (g' : Guard (M.revise R))
    (i : I) (B : Tokens) : Prop :=
  ∀ ⦃d⦄, Housed B d → ∀ ⦃X Y⦄ (f : Car (M.R i) (M.bench i).A d X Y),
    g.accepts i f → g'.accepts i (f.clone (R i))

namespace Hedge

/-- Inclusion with a book revision. -/
structure Includes (h : Hedge M) (k : Hedge (M.revise R)) : Prop where
  filter : h.st.U = k.st.U
  kit : ∀ᶠ i in h.st.U.f, h.st.K i ≤ k.st.K i
  face : h.st.F ⊆ k.st.F
  roles : ∀ᶠ i in h.st.U.f, h.roles i ⊆ k.roles i
  region : ∀ᶠ i in h.st.U.f, h.region i ≤ k.region i
  covers : ∀ᶠ i in h.st.U.f, (M.R i).Covers (R i) (h.st.K i).tokens
  guard : ∀ᶠ i in h.st.U.f, h.guard.Inherits k.guard i (h.st.K i).tokens

namespace Includes

variable {h : Hedge M} {k : Hedge (M.revise R)} (u : h.Includes k)
variable {a b : Grain M.N}
include u

theorem grown (v : h.Grown a) : k.Grown a := by
  constructor
  · rw [← u.filter]
    exact v.usage.enlarge u.kit u.face u.roles
  · rw [← u.filter]
    exact v.width.enlarge u.face
  · rw [← u.filter]
    exact v.bound

theorem twin (ha : h.Grown a) (hb : h.Grown b) (f : Shoot M a b) :
    ∀ᶠ i in h.st.U.f, (f.val i).Twin ((f.clone R).val i) := by
  filter_upwards [ha.usage.valid, hb.usage.valid, u.covers] with i v w c
  exact (f.val i).twin_clone (c.obj ((Housed.deg w).sub (Housed.deg v)))

theorem legal (ha : h.Grown a) (hb : h.Grown b) {f : Shoot M a b}
    (hf : h.Legal f) : k.Legal (f.clone R) := by
  constructor <;> rw [← u.filter]
  · exact hf.width
  · filter_upwards [u.region,u.twin ha hb f,hf.supports] with i v t s
    exact t.subst (p := fun _ v => (M.bench i).s.Supports _ v) (s.mono v)
  · filter_upwards [ha.usage.valid,hb.usage.valid,u.guard,hf.accepts] with i v w t l
    exact t ((Housed.deg w).sub (Housed.deg v)) (f.val i) l

def graph : h.grove.graph.Map k.grove.graph where
  obj x := ⟨x.val,u.grown x.property⟩
  map {x y} e := ⟨_,u.legal x.property y.property e.legal⟩

def seeds {D : Type} [AddCommGroup D] (eff : D → Prop) :
    (h.grove.seeds eff).Map (k.grove.seeds eff) :=
  u.graph.box (.id _)

omit u in
theorem refl (h : Hedge M) : h.Includes (R := M.R) h := by
  refine ⟨rfl, Eventually.of_forall (fun _ => le_rfl), fun _ a => a,
    Eventually.of_forall (fun _ => le_rfl),
    Eventually.of_forall (fun _ => le_rfl),
    Eventually.of_forall (fun _ => .refl ..),
    Eventually.of_forall (fun _ _ _ _ _ f hf => ?_)⟩
  rw [(Car.Twin.refl f).clone_eq]
  exact hf

theorem trans {R' : M.Revision} {l : Hedge (M.revise R')}
    (v : k.Includes (M := M.revise R) (R := R') l) : h.Includes l := by
  have vk := v.kit; have vr := v.roles; have ve := v.region
  have vc := v.covers; have vg := v.guard
  rw [← u.filter] at vk vr ve vc vg
  refine ⟨u.filter.trans v.filter, (u.kit.and vk).mono fun _ t => t.1.trans t.2,
    u.face.trans v.face, (u.roles.and vr).mono fun _ t => t.1.trans t.2,
    (u.region.and ve).mono fun _ t => t.1.trans t.2, ?_, ?_⟩
  · filter_upwards [u.kit,u.covers,vc] with i j s t
    exact s.trans (t.mono j.1)
  · filter_upwards [u.kit,u.covers,u.guard,vc,vg] with i j c g c' g'
    intro d d0 X Y f hf
    have d1 := d0.mono j.1
    have w := (f.twin_clone (c.obj d0)).trans
      ((f.clone (R i)).twin_clone (c'.obj d1))
    rw [w.clone_eq]
    exact g' d1 _ (g d0 f hf)

end Includes
end Hedge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {α : Type} {N C : Ac.{0}} [Tensor N]
  {F : AF N C} {A : Active F}
  {r r' : Graded N (α → ℤ)}
  {p q : Pkt N (α → ℤ)}
  {m n : Mat r A p q} {m' n' : Mat r' A p q}

theorem Mat.Twin.zero {B} (u : r.Covers r' B) (hp : p.Housed B) (hq : q.Housed B) :
    (0 : Mat r A p q).Twin (0 : Mat r' A p q) :=
  fun i j => Car.Twin.zero (u.obj ((hq j).sub (hp i)))

theorem Mat.Twin.add (t : m.Twin m') (s : n.Twin n') :
    (m + n).Twin (m' + n') :=
  fun i j => (t i j).add (s i j)

variable [QLinear C]

theorem Car.Twin.smul {g X Y} {f : Car r A g X Y} {f' : Car r' A g X Y}
    (t : f.Twin f') (x : ℚ) : (x • f).Twin (x • f') :=
  ⟨t.obj, t.subst (p := fun _ v => ArrowEq (x • f.arr) (x • v)) .rfl⟩

theorem Mat.Twin.smul (t : m.Twin m') (x : ℚ) :
    (x • m).Twin (x • m') :=
  fun i j => (t i j).smul x

end OAI.NumberTheory.Langlands.LatticeModifications
