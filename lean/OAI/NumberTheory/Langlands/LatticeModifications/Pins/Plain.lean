module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Nova
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Weft
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.RawPP.Free
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Plain embeddings for pins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open scoped Ac
open WireSys Filter Probability.Langlands.Amal

variable {A B C : Ac.{0}} [Tensor A] [Tensor B] [Tensor C]
    {P Q : WireSys C}

lemma rank_emb (e : P.Emb Q) {X Y} (f : Mor X Y) :
    P.len.rank f = Q.len.rank f := by
  change rk (P.map f ⊤) = _
  rw [← e.rk_app, e.app_map, e.app_top]
  rfl

lemma emb_free (free : P.Free)
    (r : ∀ ⦃X Y⦄ (f : Mor X Y), Q.len.rank f = P.len.rank f) :
    Nonempty (P.Emb Q) := by
  obtain ⟨e,h⟩ := P.len.exists_hom_of_rank_eq Q.len Q.strict free
    (fun f => r f)
  refine ⟨⟨e,?_,h⟩⟩
  intro Y X p
  have a := (free p).app_unique
    ((e.pull (tRight Y)).comp (P.ten.cylHom Y))
    ((Q.ten.cylHom Y).comp e)
  exact a

lemma free_ext (free : P.Free) (e t : P.Emb Q) : e = t :=
  WireSys.Emb.ext (fun p => (free p).app_unique _ _)

variable [Abel A] [Measured A]


lemma Weft.plain {I : Type} {U : UFrame I} {D P : WireSys C} {Q : I → WireSys C}
    (w : Weft U P Q) (free : D.Free)
    (e : D.Emb P) (t : ∀ i, D.Emb (Q i))
    {X} (p : D.pred X) :
    w.link (e p) (fun i => t i p) := by
  obtain ⟨_,_,f,g,rfl⟩ := free p
  simp only [RawPP.Hom.app_ppair]
  exact w.pre f (w.map g w.top)

section
variable [TensorMeasured A]

lemma rank_cat {X Y} (f : Mor X Y) :
    (ofCategory A).len.rank f = (len A).rk f := (len A).toPP_rank f

lemma free_cat : (ofCategory A).Free := by
  intro X p
  change Sb X at p
  refine ⟨_, _, aid X, p.incl, ?_⟩
  change (aid X).pull (p.incl.push ⊤) = _
  rw [Mor.aid_pull, Mor.push_top, Sb.range_incl]

lemma from_plain (J : TFun A C)
    (r : ∀ ⦃X Y⦄ (f : Mor X Y), P.len.rank (J.map f) = (len A).rk f) :
    Nonempty ((ofCategory A).Emb (P.pull J)) :=
  emb_free free_cat (fun _ _ f => (r f).trans (rank_cat f).symm)

end

variable [Abel B] [Measured B] {Λ : Type} {x : Tuple Λ B} {y : Tuple Λ A}
    {j : TFun A B} {J : TFun A C}

namespace Nova

lemma raw (free : P.Free) (k : Nova j x y J P) (σ) :
    Nonempty (P.EmbOver (k.act σ) P) := by
  obtain ⟨e⟩ := emb_free (Q := P.pull _) free (fun _ _ f => k.act_rk σ f)
  exact ⟨e.asOver⟩


def enlarge (k : Nova j x y J P) (e : P.Emb Q) : Nova j x y J Q :=
  { k with
    base := by intros; rw [← rank_emb e, k.base]
    battery := by intros; rw [← e.mass_eq, k.battery]
    test := by intros; rw [← rank_emb e, k.test]
    act_rk := by intros; rw [← rank_emb e, ← rank_emb e, k.act_rk]
    pin_limit := by intros; rw [← rank_emb e]; exact k.pin_limit _
    pin_len := by intros; rw [← e.mass_eq]; exact k.pin_len ..
    filtered := by intros; rw [← e.mass_eq]; exact k.filtered .. }

lemma realize [HasWireRealizations.{0}] [P.Independent] [P.HasTransverse]
    (k : Nova j x y J P) [k.U.CI] (free : P.Free) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D)
      (_ : TensorMeasured D) (i : TFun C D) (k' : Nova j x y J i.wireSys),
      i.wireSys.Free ∧ i.wireSys.HasTransverse ∧ k'.U.CI := by
  obtain ⟨D, _, _, _, _, i, e, _, he⟩ := P.exists_wire_realization
  exact ⟨D, _, _, _, _, i, k.enlarge e, free.of_surjective e.toHom (fun p => he p),
    (e.inv he).hasTransverse, inferInstanceAs k.U.CI⟩

end Nova
end OAI.NumberTheory.Langlands.LatticeModifications.Pins
