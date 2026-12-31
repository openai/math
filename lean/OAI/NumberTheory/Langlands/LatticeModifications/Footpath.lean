module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChainOps
public import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field
import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint

/-! # Rank-one paths over a field -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type}

namespace Footpath
private def Steps (L M : Lats p n E k) : Prop :=
  ∃ (w : List (Step n E)) (x : Chain p w k), x.src = L ∧ x.tgt = M ∧ ∀ s ∈ w, s.rank = 1

variable {L M N : Lats p n E k}

section
omit [ZeroCast k p] [PerfectRing k p]

private lemma refl (L : Lats p n E k) : Steps L L :=
  ⟨[], .nil _ L, rfl, rfl, by simp⟩

private lemma trans (h : Steps L M) (g : Steps M N) : Steps L N :=
  let ⟨_,x,a,b,c⟩ := h
  let ⟨_,y,d,e,f⟩ := g
  ⟨_, x.append y (b.trans d.symm), a, e, fun _ hs => (List.mem_append.mp hs).elim (c _) (f _)⟩

private lemma symm (h : Steps L M) : Steps M L :=
  let ⟨_,x,a,b,c⟩ := h
  ⟨_, x.rev Step.rev (fun _ _ _ => Step.Rel.rev), b,a, by simpa⟩

end

private lemma changeOne [DecidableEq E] (L : Lats p n E k) (i : E) (A B : Lat p n k) :
    Steps (Function.update L i A) (Function.update L i B) := by
  let f := Function.update L i
  have walk {X Y} (h : X ≤ Y) : Steps (f X) (f Y) := by
    refine Lat.down_induction (fun x y => Steps (f x) (f y)) (fun _ => refl _) ?_ h
    intro X Y Z _ d g
    refine trans g ⟨_, .single ⟨i,false,1,by decide,d.rank_le⟩ (f Y) (f Z) ?_, rfl,rfl,by simp⟩
    exact ⟨by simpa [f] using d, fun j (h : j ≠ i) => by simp [f,h]⟩
  exact trans (walk le_sup_left) (symm (walk le_sup_right))

private lemma walk [Finite E] (L M : Lats p n E k) : Steps L M := by
  classical
  have := Fintype.ofFinite E
  suffices ∀ s : Finset E, ∀ L, (∀ i ∉ s, L i = M i) → Steps L M from
    this Finset.univ L (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro L h
    rw [funext (fun i => h i (by simp))]
    exact refl M
  | @insert i s _ ih =>
    intro L h
    have u := changeOne L i (L i) (M i)
    rw [Function.update_eq_self] at u
    refine trans u (ih _ fun j hj => ?_)
    by_cases h' : j = i
    · subst j; simp
    · simpa [h'] using h j (by simp [hj,h'])

lemma hom [Finite E] (l m : pt k ⟶ latSpace p k n E) :
    ∃ (w : List (Step n E)) (x : pt k ⟶ chain p k w),
      x ≫ chain.src .. = l ∧ x ≫ chain.tgt .. = m ∧ ∀ s ∈ w, s.rank = 1 := by
  obtain ⟨L,e⟩ := Lats.pt_bijective.surjective (l.app (A := baseAlg k) default)
  obtain ⟨M,h⟩ := Lats.pt_bijective.surjective (m.app (A := baseAlg k) default)
  obtain ⟨w,y,u,v,a⟩ := walk (k := k) L M
  subst L M
  let q := Chain.pt (A := baseAlg k) y
  refine ⟨w,(ptIso k).hom ≫ ofPoint q,Space.hom_ext fun A _ => ?_,Space.hom_ext fun A _ => ?_,a⟩
  · exact ((chain.src ..).naturality (fromBase A) q).trans
      ((congrArg ((latSpace ..).map _) e).trans (l.naturality ..).symm)
  · exact ((chain.tgt ..).naturality (fromBase A) q).trans
      ((congrArg ((latSpace ..).map _) h).trans (m.naturality ..).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Footpath
