module

public import OAI.NumberTheory.Langlands.AG.GD.Action.Swing
public import OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant.RelativeAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Corr
public import OAI.NumberTheory.Langlands.LatticeModifications.GD
public import OAI.NumberTheory.Langlands.LatticeModifications.Transport
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-! # The action of the jet groupoid on chains and pairs -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {l : ℕ∞} {u v : List (Step n E)}


namespace isoJet

lemma transport_follow {A : CommAlgCat.{0} k} (a b : isoJet p k n E l A) (e)
    (x : chain p k u A) (h ha hb) :
    transport (follow a b e) x h = transport b (transport a x ha) hb := by
  refine ZariskiSep.eq_of_locEq (((locally_gauge a).and (locally_gauge b)).mono ?_)
  rintro B φ ⟨⟨N,g,hg⟩,⟨M,t,ht⟩⟩
  have hf : (isoJet ..).map φ (follow a b e) = ofGauge l N (t * g) := by
    simp [map_follow, ← hg, ← ht]
  rw [transport_rule φ _ hf, transport_rule φ _ ht.symm, transport_rule φ _ hg.symm,
    Gr.Ac.mul_act]

end isoJet
open isoJet

variable (p k)

abbrev JetReaches (l : ℕ∞) (u : List (Step n E)) : Prop :=
  (u.length : ℕ∞) + u.length ≤ l

def chain.jetAction (h : JetReaches l u) :
    (gd p k n E l).Action (chain.src p k u) where
  act a x e := transport a x (canTransport e h)
  app_act _ _ e := transport_src_of (canTransport e h) e
  act_map _ _ _ _ := (map_transport ..).symm
  act_id := by
    intro A L x e
    change transport ((isoJet.refl ..).app L) x _ = _
    simp only [← ofGauge_one, transport_ofGauge, Gr.Ac.one_act]
  act_comp _ _ _ _ _ := transport_follow ..


variable (hu : JetReaches l u) (hv : JetReaches l v)

def pair.jetAction :
    (gd p k n E l).Action (pair.fst p k u v ≫ chain.src ..) where
  act a x e := ⟨((chain.jetAction p k hu).act a x.val.1 e,
    (chain.jetAction p k hv).act a x.val.2 (e.trans (congrArg Prod.fst x.property))), by
      exact Prod.ext (carry_congr rfl (congrArg Prod.fst x.property) ..)
        (carry_congr rfl (congrArg Prod.snd x.property) ..)⟩
  app_act _ _ e := (chain.jetAction p k hu).app_act _ _ e
  act_map _ _ x e := Subtype.ext (Prod.ext
    ((chain.jetAction p k hu).act_map _ _ x.val.1 e)
    ((chain.jetAction p k hv).act_map _ _ x.val.2 (e.trans (congrArg Prod.fst x.property))))
  act_id _ x e := Subtype.ext (Prod.ext
    ((chain.jetAction p k hu).act_id _ x.val.1 e)
    ((chain.jetAction p k hv).act_id _ x.val.2 (e.trans (congrArg Prod.fst x.property))))
  act_comp _ _ x _ e := Subtype.ext (Prod.ext
    ((chain.jetAction p k hu).act_comp _ _ x.val.1 _ e)
    ((chain.jetAction p k hv).act_comp _ _ x.val.2 _ (e.trans (congrArg Prod.fst x.property))))

lemma pair.equivariant_fst :
    (pair.jetAction p k hu hv).Equivariant (chain.jetAction p k hu) (GD.refl _) (pair.fst ..) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

lemma pair.equivariant_snd :
    (pair.jetAction p k hu hv).Equivariant (chain.jetAction p k hv) (GD.refl _) (pair.snd ..) :=
  ⟨fun x => congrArg Prod.fst x.property.symm, fun _ _ _ => rfl⟩


variable {p k}
namespace Corr

variable {S T : Space k}
  {x : T ⟶ pair p k u v} {g : T ⟶ S} {t : S ⟶ chain p k u}
  (s : IsPullback x g (pair.fst ..) t)
  (a : S ⟶ isoJet p k n E l) (ha : a ≫ isoJet.src .. = t ≫ chain.src ..)

def swingChain : S ⟶ chain p k u :=
  pb.lift a t ha ≫ (chain.jetAction p k hu).action

def swingPair : T ⟶ pair p k u v :=
  (pair.equivariant_fst p k hu hv).onRelative.swing s (pb.lift a t ha) rfl

lemma swingSquare :
    IsPullback (swingPair hu hv s a ha) g (pair.fst ..) (swingChain hu a ha) :=
  GD.Action.swingSquare ..

lemma swingChain_app {A} (b : S A) :
    (swingChain hu a ha).app b = transport (a.app b) (t.app b)
      (canTransport (congrArg (·.app b) ha) hu) := rfl

@[reassoc] lemma swingPair_fst :
    swingPair hu hv s a ha ≫ pair.fst .. = g ≫ swingChain hu a ha :=
  (swingSquare ..).w

@[reassoc] lemma swingPair_snd :
    swingPair hu hv s a ha ≫ pair.snd .. =
      swingChain hv (t := x ≫ pair.snd ..) (g ≫ a)
        (by rw [Category.assoc,ha,←Category.assoc,←s.w,Category.assoc,pair.condition_src]; rfl) :=
  rfl


variable [BM (Space k)] [Biv (Space k)]

lemma base_swing (hh : BAcyclic (isoJet.src p k n E l))
    (hf : BRep (pair.fst p k u v)) (α : Corr p k u v) :
    α.base (swingSquare hu hv s a ha) = α.base s := by
  exact (pair.equivariant_fst p k hu hv).onRelative.base_swing
    s (pb.lift a t ha) rfl hf (hh.base (pb.isPullback ..)) α

end Corr
end OAI.NumberTheory.Langlands.LatticeModifications
