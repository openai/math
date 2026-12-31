module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Spec
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord.Frame

/-!
# Rank-one reduction

Concord follows from Unity and a raw-reader resolution lemma.
The key is that, for `f` into a generator, the arrow seen by a live test,
under the raw identification on that generator, is natural in the
test (in the live domain). So common resolution of the test provides
a simultaneous splitting as required by the frame lemma.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord

open _root_.CategoryTheory CategoryTheory.Limits DG Emission PIT Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}

/-- Packet arrows resolving through q in both testers,
with common raw readings at the chosen generator. -/
def Resolves (j : P.seed.Obj) (p q : Joint P π) : Prop :=
  ∃ (n : ℕ) (a : Fin n → (p.left ⟶ q.left)) (b : Fin n → (q.left ⟶ p.left))
    (c : Fin n → (p.right ⟶ q.right)) (d : Fin n → (q.right ⟶ p.right)),
    (∑ i, a i ≫ b i) = 𝟙 _ ∧
    (∑ i, c i ≫ d i) = 𝟙 _ ∧
    (∀ i, P.roll.map j (a i) = (roll P π).map j (c i)) ∧
    (∀ i, P.roll.map j (b i) = (roll P π).map j (d i))

/-- Horizontal resolutions through packets of rank one. -/
def RankBridge (P : Bonus.Port K T) (π : (I → Tokens) → Prop) : Prop :=
  ∀ (p : Joint P π), 0 < (small P).test.rank p.left →
    ∀ j, p.live j → ∃ q : Joint P π,
      (small P).test.rank q.left = 1 ∧ q.live j ∧ Resolves j p q ∧ Resolves j q p

section Eval

omit [Serre.Available.{0}]
variable {ι : Type} {S : Test ι} {M : DGCat.{0}} {p q : S.Packet}

private theorem rank_zero (r : S.Ranked) (hp : S.rank p = 0)
    (X : (S.Rep M).Obj) :
    IsZero (((S.observe M).obj X).obj p) :=
  X.h.map_isZero (r.zero hp)

private theorem split_eval {G : Graph} (R : Roll G S.Packet M.Obj)
    {X Y : (S.Rep M).Obj} (f : X ⟶ Y)
    (i) (v : R.Vertex ((S.observe M).obj Y) i)
    (hp : R.live i p) (hq : R.live i q)
    {n : ℕ} (a : Fin n → (p ⟶ q)) (b : Fin n → (q ⟶ p))
    (hs : (∑ j, a j ≫ b j) = 𝟙 p) :
    Split (((S.observe M).map f).app p ≫ (v.iso p hp).hom)
      (((S.observe M).map f).app q ≫ (v.iso q hq).hom)
      (fun j => R.map i (a j)) (fun j => R.map i (b j)) := by
  let F := (S.observe M).obj X
  have : F.Additive := inferInstanceAs (S.gen ⋙ X.h).Additive
  refine ⟨fun j => F.map (a j), fun j => F.map (b j), ?_, ?_, ?_⟩
  · simp only [← F.map_comp, ← F.map_sum, hs, F.map_id]
    rfl
  · intro j
    rw [NatTrans.naturality_assoc, Category.assoc, v.naturality _ hp hq]
  · intro j
    rw [NatTrans.naturality_assoc, Category.assoc, v.naturality _ hq hp]

end Eval

section

variable {Y : Mint P.heart} {m : Seal.Mode} {e : P.Extension} {z : P.Sibling m e}
variable (w : P.Monitor s Y π z)
  (x : P.bill.studio.Sightline P.F.cone m Y)
  {j : P.seed.Obj}

-- Improve defeq cost on composites
set_option backward.isDefEq.lazyProjDelta false in
private theorem resolved
    (p q : Joint P π) (hp : p.live j) (hq : q.live j)
    (r : Resolves j p q) {X} (f : X ⟶ P.earned m j) :
    Common
      ((P.bill.studio.seen P.F.cone m Y p.left).map f ≫ (x.iso (P.key j) p.left hp).hom)
      ((w.seen p.right).map f ≫ (w.iso j p.right hp).hom)
      ((P.bill.studio.seen P.F.cone m Y q.left).map f ≫ (x.iso (P.key j) q.left hq).hom)
      ((w.seen q.right).map f ≫ (w.iso j q.right hq).hom) := by
  obtain ⟨n, a, b, c, d, hab, hcd, hac, hbd⟩ := r
  refine ⟨n, fun i => Y.up.map (P.roll.map j (a i)), fun i => Y.up.map (P.roll.map j (b i)), ?_, ?_⟩
  · exact split_eval _ ((P.bill.studio.look Y P.F.cone m).h.map f) _ (x.vertex (P.key j))
      hp hq a b hab
  · simp only [hac, hbd]
    exact split_eval (p := p.right) (q := q.right) _ (w.view.h.map f) _ (w.frame.vertex j)
      hp hq c d hcd

end

theorem of_bridge (unit : P.Unity s)
    (bridges : ∀ π, (stock P π).Arsenal s → RankBridge P π)
    (pr : ∀ π, (stock P π).Arsenal s → Pair P s π) : P.Concord s := by
  intro Y y π ar m e cert z w x p j hp X f D g mono
  have sm := (pr π ar).validSmall.rich.toRanked
  rcases (sm.rank_nonneg p.left).eq_or_lt with h0 | hpos
  · exact presents_iff_of_zero (m := g)
      (rank_zero sm h0.symm ((P.bill.studio.look Y P.F.cone m).h.obj X))
      (rank_zero (p := p.right) (pr π ar).valid.rich.toRanked h0.symm (w.view.h.obj X))
  · obtain ⟨q, one, hq, forth, back⟩ := bridges π ar p hpos j hp
    obtain ⟨i, hi⟩ := unit Y y π ar m cert z w x q one
    refine (resolved w x p q hp hq forth f).compare (resolved w x q p hq hp back f) ?_ mono
    refine ⟨i.app X, ?_⟩
    change i.hom.app X ≫ _ = _
    exact (i.hom.naturality_assoc f _).symm.trans (congrArg (_ ≫ ·) (hi j hq))

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord
