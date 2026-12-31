module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Season

/-!
# Hearing WK prices at a rig

A supported WK expression on a rig can be said to *broadcast*
an Aster Ledger value. This means: when one evaluates that value
on high enough rigs, testing by **any** rational-linear functional on WK
(after support enlargement), that evaluation coincides with use of
the pulled expression followed by that test.

Multiple broadcasts for the same value give WK comparisons by
enlarging support to serve a common list of cap requests.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Stars Ordnance Filter _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} [ReelBase R]
  {i : R.I} {X Y : A.Rig} {s : Seat (rig X)}


/-- Expressions: specify a complex value for each rational-linear
functional on WK. In particular, any linear combination of WK
classes with complex coefficients. -/
abbrev Speech (X : A.Rig) (s : Seat (rig X)) := (s.node.K →ₗ[ℚ] ℂ) → ℂ

abbrev Holds (r : X.Arrow Y) (s : Seat (rig X)) (t : Seat (rig Y)) :=
  ptMap r.transplant.sp ⁻¹' s.cap ⊆ t.cap

abbrev wire (r : X.Arrow Y) {s : Seat (rig X)} {t : Seat (rig Y)} (h : Holds r s t) :
    t.node.Map s.node :=
  ⟨_,r.transplant.map,h⟩

/-- Broadcasting. -/
def Air (X : A.Rig) (s : Seat (rig X)) (w : Speech X s) (g : Ledger A i) :=
  ∃ p : Labeled A → ℂ, g = p ∧
    ∀ᶠ l in season A i, ∀ (r : X.Arrow l.1) (h : Holds r s l.2.seat),
      p l = w (l.2.test.comp (wire r h).kPull)

namespace Air

lemma zero : Air X s 0 (0 : Ledger A i) :=
  ⟨0,rfl,Eventually.of_forall fun _ _ _ => rfl⟩

variable {v w : Speech X s} {f g : Ledger A i}

lemma add (a : Air X s v f) (b : Air X s w g) : Air X s (v + w) (f + g) := by
  obtain ⟨p,rfl,a⟩ := a
  obtain ⟨q,rfl,b⟩ := b
  refine ⟨p+q,rfl,?_⟩
  filter_upwards [a,b] with l u t r h
  rw [Pi.add_apply,u r h,t r h]
  rfl

lemma smul (a : Air X s v f) (c : ℂ) : Air X s (c • v) (c • f) := by
  obtain ⟨p,rfl,a⟩ := a
  refine ⟨c • p,rfl,?_⟩
  filter_upwards [a] with l u r h
  rw [Pi.smul_apply,u r h]
  rfl

lemma sum {ι : Type*} {w : ι → Speech X s} {g : ι → Ledger A i}
    (a : ∀ k, Air X s (w k) (g k)) (t : Finset ι) :
    Air X s (∑ k ∈ t, w k) (∑ k ∈ t, g k) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert _ _ h ih => rw [Finset.sum_insert h,Finset.sum_insert h]; exact (a _).add ih

end Air


namespace Air

private lemma map_ext {k : Type} [Field k] {M N : Node k} (u v : M.Map N)
    (a : u.f = v.f) (b : u.map.arr = v.map.arr) : u = v := by
  obtain ⟨_,⟨_⟩,_⟩ := u
  obtain ⟨_,⟨_⟩,_⟩ := v
  cases a; cases b; rfl

variable {a : ℕ} {q : Year A a} {α : Type} [Finite α]

lemma via_wire {d : A.D.Dye α} {u : q.Sel i X α} (m : u.Reads X.r.scan (q.yes.light i d))
    (c : cap (small X u) ⊆ s.cap)
    {Z : A.Rig} {t : Seat (rig Z)} (r : X.Arrow Z) (h : Holds r s t) :
    ∃ v : q.Sel i Z α, v.Reads Z.r.scan (q.yes.light i d) ∧
      ∃ b, bill t (small Z v) b = (wire r h).trans (bill s (small X u) c) := by
  let v : q.Sel i Z α := r.map.layer.reed.trans u
  have mv : v.Reads Z.r.scan _ := Reed.Map.Reads.trans (q := X.r.scan) r.reads m
  let p := (wire r h).trans (bill s (small X u) c)
  have e : (small Z v).f = p.f := by
    change _ ≫ _ ≫ _ = r.map.special.map ≫ X.M.special.map ≫ u.f
    rw [← Category.assoc r.map.special.map,r.map.special.over,Category.assoc]
    rfl
  have b : cap (small Z v) ⊆ t.cap := by
    rw [cap,e]
    exact p.sub
  have eq : bill t (small Z v) b = p := by
    refine map_ext _ _ e ?_
    refine ((small Z v).eqv.gd_congr (r.map.special.equivariant.trans (small X u).eqv) e).trans ?_
    exact congrArg GD.Map.arr (r.map.special.equivariant.gd_trans (small X u).eqv)
  exact ⟨v,mv,b,eq⟩

lemma hear [ScanAPI R] {d : A.D.Dye α} {u : q.Sel i X α} (m : u.Reads X.r.scan (q.yes.light i d))
    (c : cap (small X u) ⊆ s.cap) (x : (q.node i α).K) :
    Air X s (fun test => test ((bill s (small X u) c).kPull x)) (q.hear i d x) := by
  refine ⟨fun l => q.spot i d l x, rfl, Eventually.of_forall ?_⟩
  rintro ⟨Z,t⟩ r h
  obtain ⟨v,mv,b,eq⟩ := via_wire m c r h
  let p := (wire r h).trans (bill s (small X u) c)
  dsimp only
  rw [q.spot_eq ⟨Z,t⟩ mv b,eq]
  exact congrArg t.test (WK.pullG_trans (wire r h).map (bill s _ c).map
    (wire r h).sub (bill s (small X u) c).sub p.sub x)

end Air

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
