module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Scope

/-!
# Prism criterion I: composite

Low row-carrier criterion for compatibility of two consecutive lenses with
a third one. We expose both the criterion formatted on the scopes and one on
each component of the first specialization (first foot).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {G : Type} [AddCommGroup G]
variable {I J L : Type}

/-- Comparing fractions on one fiber. Written for a further branch `q`,
with a scope `g`. Only `q.over` matters here.
Pattern f --F→ (a,b). Then b --g→ (s,t), a --g→ (s,u).
Require f --H→ (u,t). -/
def Foot.Chains {x : Rod K G} {y : J → Rod K G} {z : L → Rod K G}
    {V D : UFrame J} {W : UFrame L} {q : V.Branch W}
    (F : Foot x D y) (g : Scope y q z) (H : Foot x (q.after D) z) : Prop :=
  ∀ (c d : Atom K G) (f : x.entry c d) (a : ∀ j, (y j).peg c)
    (b : ∀ j, (y j).entry c d) (s u : ∀ k, (z k).peg c) (t : ∀ k, (z k).entry c d),
    F.Sail c d f a b →
    (∀ᶠ j in D.f, ∃ h, (g.foot j h).Peg c (a j) s u ∧
      (g.foot j h).Sail c d (b j) s t) →
    H.Sail c d f u t

namespace Scope
variable {x : I → Rod K G} {y : J → Rod K G} {z : L → Rod K G}
variable {U : UFrame I} {V : UFrame J} {W : UFrame L}
variable {p : U.Branch V} {q : V.Branch W}
variable (F : Scope x p y) (g : Scope y q z) (H : Scope x (p.trans q) z)

/-- Global criterion comparing sails for two paths. -/
def Chains : Prop :=
  ∀ (c d : I → Atom K G)
    (f : ∀ i, (x i).entry (c i) (d i))
    (a : ∀ j, (y j).peg (c (p.base j)))
    (b : ∀ j, (y j).entry (c (p.base j)) (d (p.base j)))
    (s u : ∀ k, (z k).peg (c (p.base (q.base k))))
    (t : ∀ k, (z k).entry (c (p.base (q.base k))) (d (p.base (q.base k)))),
    F.Sail c d f a b →
    g.Peg (c ∘ p.base) a s u →
    g.Sail (c ∘ p.base) (d ∘ p.base) b s t →
    H.Sail c d f u t

section
omit [Serre.Available] in
private theorem double_slice (X : I → L → Type) [∀ i k, Nonempty (X i k)]
    (s : ∀ k, X (p.base (q.base k)) k) (j : J) :
    ∀ᶠ k in (q.over j).f, q.slice (fun v k => X (p.base v) k) s j k =
      (p.trans q).slice X s (p.base j) k := by
  filter_upwards [q.back j] with k hk
  subst j
  rw [q.slice_base]
  exact ((p.trans q).slice_base X s k).symm

variable {F g H}

/-- Row criterion. -/
theorem chains_of_fiber (wf : F.Whole) (wg : g.Whole)
    (e : ∀ᶠ i in U.f, ∀ h h', (F.foot i h).Chains g (H.foot i h')) :
    F.Chains g H := by
  intro c d f a b s u t h ha hb
  let Q (i : I) (k : L) := (z k).peg (c i)
  let R (i : I) (k : L) := (z k).entry (c i) (d i)
  filter_upwards [wf, e, h, p.eventually_iff.mp wg,
    p.eventually_iff.mp ha, p.eventually_iff.mp hb] with i w ee hh gg hha hhb
  intro w'
  refine ee w w' _ _ _ _ _ ((p.trans q).slice Q s i) _ _ (hh w) ?_
  filter_upwards [gg, hha, hhb, p.back i] with j g₀ hx hy he
  subst i
  rw [p.slice_base, p.slice_base]
  refine ⟨g₀,(hx g₀).congr (double_slice (p := p) Q s j) (double_slice (p := p) Q u j),
    (hy g₀).congr (double_slice (p := p) Q s j) (double_slice (p := p) R t j)⟩

end
end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
