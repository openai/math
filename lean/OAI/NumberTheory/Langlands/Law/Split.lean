module

public import OAI.NumberTheory.Langlands.Law.Port
public import OAI.NumberTheory.Langlands.Law.Pair

/-!
# Invariance under split enlargements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {A B C D : Ac.{0}}

namespace RespectsSplit

variable {r : ∀ {X Y : C}, Mor X Y → ℝ} (hr : RespectsSplit r) {X Y : C}

include hr

theorem pre_iso {Z} (e : IsoA Z X) (f : Mor X Y) : r (e.hom ≫ₐ f) = r f :=
  hr.pre e.inv_hom _

theorem post_iso {Z} (e : IsoA Y Z) (f : Mor X Y) : r (f ≫ₐ e.hom) = r f :=
  hr.post e.hom_inv _

theorem sq {X' Y'} (i : IsoA X X') (j : IsoA Y Y') {f g}
    (h : f ≫ₐ j.hom = i.hom ≫ₐ g) : r f = r g := by
  rw [← hr.post_iso j f, h, hr.pre_iso]

theorem map (F : AF B C) : RespectsSplit (fun f => r (F.map f)) where
  pre h f := by
    rw [F.map_seq]
    exact hr.pre (by rw [← F.map_seq, h, F.map_aid]) _
  post h f := by
    rw [F.map_seq]
    exact hr.post (by rw [← F.map_seq, h, F.map_aid]) _

variable [Tensor A]


theorem rk_internal (S : ActionA C A) (f : Mor X Y) :
    (internal S r).rk f = r f := by
  rw [TLaw.rk, internal, Test.pair_one]
  exact hr.sq (S.unit _) (S.unit _) (S.unit_nat f)

theorem balanced_internal (S : ActionA C A) : IsBalanced S (internal S r) :=
  fun _ => (hr.rk_internal S _).symm

end RespectsSplit

variable [Tensor A]

/-- Pull compatibility back through any functor with intertwining
isomorphism, not necessarily a coherent module functor. -/
theorem IsBalanced.pull {S : ActionA C A} {L : TLaw C A}
    (h : IsBalanced S L) (hr : RespectsSplit L.rk)
    {T : ActionA B A} (F : AF B C)
    (e : BiAI (S.pre F (AF.id A)) (T.post F)) :
    IsBalanced T (L.pull F) := by
  intro t
  rw [L.pull_rk, Test.pair, t.left.map_pair]
  exact (h (t.map F (AF.id A))).trans (hr.sq _ _ (Fmt.pair_biAI e t.left t.right))

end OAI.NumberTheory.Langlands.Law

