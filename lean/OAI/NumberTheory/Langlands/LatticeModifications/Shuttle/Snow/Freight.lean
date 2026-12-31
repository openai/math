module
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Winter freight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {U : UFrame I}
variable {x y : Post M} {h k : I → Tokens} {δ ε : I → Grade} {v w : I → Qty} {r : I → ℝ}

def cup (h k : I → Tokens) := fun i => h i ∪ k i
abbrev bare : I → Tokens := fun _ => ∅

def Inside (s : Station I) (h k : I → Tokens) := ∀ᶠ i in s.U.f, h i ⊆ k i
def Apart (s : Station I) (h k : I → Tokens) := ∀ᶠ i in s.U.f, Disjoint (h i) (k i)
abbrev Patch (s : Station I) (h : I → Tokens) :=
  Allowed s.U s.K s.F h ∧ Spare s.U h

variable {l : I → Tokens}

lemma Inside.refl : Inside s h h := .of_forall fun _ => le_rfl
lemma Inside.trans (a : Inside s h k) (b : Inside s k l) : Inside s h l := by
  filter_upwards [a,b] with _ x y using x.trans y
lemma Inside.left : Inside s h (cup h k) := .of_forall fun _ => Finset.subset_union_left
lemma Inside.right : Inside s k (cup h k) := .of_forall fun _ => Finset.subset_union_right
lemma Inside.pair (a : Inside s h l) (b : Inside s k l) : Inside s (cup h k) l := by
  filter_upwards [a,b] with _ x y using Finset.union_subset x y

lemma Apart.symm (a : Apart s h k) : Apart s k h := by
  filter_upwards [a] with _ x using x.symm
lemma Apart.weaken (a : Apart s h k) (e : Inside s l k) : Apart s h l := by
  filter_upwards [a,e] with _ x y using x.mono_right y
lemma Apart.pair (a : Apart s h l) (b : Apart s k l) : Apart s (cup h k) l := by
  filter_upwards [a,b] with _ x y using Finset.disjoint_union_left.mpr ⟨x,y⟩

lemma Patch.mono (a : Patch s h) (e : Inside s k h) : Patch s k :=
  ⟨a.1.mono e, a.2.mono e⟩
lemma Patch.pair (a : Patch s h) (b : Patch s k) : Patch s (cup h k) :=
  ⟨a.1.union b.1, a.2.union b.2⟩

/-- Exact freight certificate. -/
structure Path (s : Station I) (x : Post M) (h : I → Tokens) (δ : I → Grade)
    (v : I → Qty) : Prop where
  patch : Patch s h
  term : ∀ᶠ i in s.U.f, ∀ j, ∃ X : Tokens,
    X ⊆ h i ∧ deg X + δ i = ((x i).term j).g ∧ X.width = v i

lemma Path.mul (a : Path s x h δ v) (b : Path s y k ε w) (d : Apart s h k) :
    Path s (x.mul y) (cup h k) (δ + ε) (v+w) := by
  refine ⟨a.patch.pair b.patch,?_⟩
  filter_upwards [a.term,b.term,d] with i p q e
  rintro ⟨j,l⟩
  obtain ⟨X,Xs,gx,wx⟩ := p j
  obtain ⟨Y,Ys,gy,wy⟩ := q l
  have dj := e.mono Xs Ys
  refine ⟨_,Finset.union_subset_union Xs Ys,?_,?_⟩
  · rw [deg_union dj, Pi.add_apply, add_add_add_comm, gx, gy]; rfl
  · rw [Tokens.width_union dj, wx, wy, Pi.add_apply]

lemma Path.use (a : Path s x h 0 v) : Inside s x.use h := by
  filter_upwards [a.term] with i p
  refine x.use_subset _ (fun j => ?_)
  obtain ⟨_,e,f,-⟩ := p j
  rw [Pi.zero_apply,add_zero] at f
  rw [word_of f]
  exact e

/-- Freight with lower bound on width, upper bound on mass. -/
structure Cargo (s : Station I) (x : Post M) (h : I → Tokens) (δ : I → Grade)
    (z : Qty) (r : I → ℝ := 1) : Prop where
  track : ∃ v t, Path s x h δ v ∧ Approaches s.U s.F v t ∧ z ≤ t
  mass : ∃ b, ∀ᶠ i in s.U.f, weight M x i * r i ≤ b

namespace Cargo

variable {z t : Qty}

lemma patch (a : Cargo s x h δ z r) : Patch s h :=
  let ⟨_,_,p,_⟩ := a.track
  p.patch

lemma wt (a : Cargo s x h δ z) :
    ∃ b, ∀ᶠ i in s.U.f, weight M x i ≤ b := by simpa using a.mass

lemma mul (a : Cargo s x h δ z) (b : Cargo s y k ε t r) (d : Apart s h k) :
    Cargo s (x.mul y) (cup h k) (δ+ε) (z+t) r := by
  constructor
  · obtain ⟨_,_,p,e,j⟩ := a.track
    obtain ⟨_,_,q,f,k⟩ := b.track
    exact ⟨_,_,p.mul q d,e.add f,add_le_add j k⟩
  · obtain ⟨A,hA⟩ := a.wt
    obtain ⟨B,hB⟩ := b.mass
    refine ⟨A * max 0 B, ?_⟩
    filter_upwards [hA,hB] with i m n
    rw [weight_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (n.trans (le_max_right 0 _)) (weight_nonneg ..)).trans
      (mul_le_mul_of_nonneg_right m (le_max_left ..))

lemma down (a : Cargo s x h δ z r) (e : t ≤ z) : Cargo s x h δ t r :=
  let ⟨_,_,p,u,k⟩ := a.track
  ⟨⟨_,_,p,u,e.trans k⟩,a.mass⟩

lemma changeDebt (a : Cargo s x h δ z r) (e : δ =ᶠ[s.U.f] ε) :
    Cargo s x h ε z r := by
  obtain ⟨_,_,p,u,k⟩ := a.track
  refine ⟨⟨_,_,⟨p.patch,?_⟩,u,k⟩,a.mass⟩
  filter_upwards [p.term,e] with i t g
  rwa [← g]

lemma bare_mul (a : Cargo s x h δ z) (b : Cargo s y bare ε 0 r) :
    Cargo s (x.mul y) h (δ+ε) z r := by
  have d := a.mul b (.of_forall fun _ => Finset.disjoint_empty_right _)
  rwa [add_zero, show cup h bare = h from funext fun _ => Finset.union_empty _] at d

lemma boxes (a : Cargo s x h δ 0 r) : ∃ R, ∀ᶠ i in s.U.f, ∀ j, ∃ X : Tokens,
    X ⊆ h i ∧ deg X + δ i = ((x i).term j).g ∧ Box s.F (s.K i) R X := by
  obtain ⟨_,_,p,u,k⟩ := a.track
  obtain ⟨b,e⟩ := bounded_col u.current u.tendsto
  refine ⟨b,?_⟩
  filter_upwards [p.term, a.patch.1.valid, a.patch.1.fits, u.current, u.le, e]
    with i t hj f cur lo b j
  obtain ⟨X,y,g,q⟩ := t j
  refine ⟨X,y,g,y.trans hj,f.mono y,q.symm ▸ cur,q.symm ▸ k.trans lo,fun c => ?_⟩
  rw [Tokens.widthR, q]
  exact_mod_cast (le_abs_self _).trans (b c)

end Cargo

structure Air (s : Station I) (x : Post M) (h : I → Tokens) (z : Qty) : Prop where
  path : Path s x h 0 (fun _ => z)
  wt : Tendsto (weight M x) s.U.f (𝓝 1)

variable {z t : Qty}

lemma Air.mul (a : Air s x h z) (b : Air s y k t) (d : Apart s h k) :
    Air s (x.mul y) (cup h k) (z+t) :=
  ⟨by simpa only [add_zero] using! a.path.mul b.path d, by
    have u := a.wt.mul b.wt
    rw [one_mul] at u; exact u.congr fun _ => (weight_mul ..).symm⟩

lemma Air.cargo (a : Air s x h z) (u : s.F.supports z) : Cargo s x h 0 z :=
  ⟨⟨_,_,a.path,.const u,le_rfl⟩,2,
    (a.wt.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))).mono fun i h => by simpa using h⟩

lemma Patch.empty : Patch s bare := ⟨.empty, .empty⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
