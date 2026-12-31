module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmberSpray
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coal.Flicker
import OAI.NumberTheory.Langlands.LatticeModifications.Choke
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-! Passive power-up in the gear subquotient, with uniform flame comparison. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT ArithmeticShtukas
open scoped Ac

variable {B : Bench} {G : Type} [AddCommGroup G] {R : Graded B.N G}
variable (c : Coat R) (s : Socket B)
variable {X Y Z D E : B.N} {g h k : G}

namespace Socket

abbrev Jar (X : B.N) := Sb (s.eye.eval X)

def drought (a : Coal X) (H : s.Jar X) :=
  gap (s.rcyl a.F H) (s.eye.eval.map a.p).range

def jet (m : Mor (X ⊗ₒ Y) Z) (f : Mor D (Y ⊗ₒ E)) :=
  s.eye.eval.map (Palet.plug f m)

def spark (m : Mor (X ⊗ₒ Y) Z) (f : Mor D (Y ⊗ₒ E)) (H : s.Jar X) (K : s.Jar Z) :=
  gap ((s.jet m f).push (s.rcyl D H)) (s.rcyl E K)

lemma spark_flame (m : Mor (X ⊗ₒ Y) Z) (f : Mor D (Y ⊗ₒ E)) (H : s.Jar X) (K : s.Jar Z) :
    s.spark m f H K = s.palet.flame H m K f :=
  gap_eq ..

lemma drought_famine (a : Coal X) (H : s.Jar X) :
    s.drought a H = s.palet.famine H ⊥ a := by
  rw [Palet.famine,s.palet.wr_bot,sup_bot_eq,Palet.plume,Palet.map,Mor.push_top]
  rfl
end Socket

namespace Coat

def reheat (a : Coal (c.B.v h)) : Coal (R.v h) := a.send (c.sputter h)

lemma spark_reheat (a : Coal (c.B.v h))
    (ha : s.palet.plume a ≤ s.rcyl a.F (c.crown s h).hi)
    (e : g+h=k) (H : s.Jar (R.v g)) (K : s.Jar (R.v k)) :
    s.spark (R.mul e) (c.reheat a).ray H K =
      s.spark (c.B.mul e) a.ray ((c.crown s g).pull H) ((c.crown s k).pull K) := by
  rw [reheat,Coal.ray_send]
  exact (c.spray s e
    ((s.eye.eval.map a.ray).push_top.ge.trans (a.ray_lands s.palet ha)) H K).symm

lemma drought_reheat (a : Coal (c.B.v h)) :
    s.drought (c.reheat a) ⊤ ≤ s.drought a (c.crown s h).hi := by
  rw [Socket.drought,s.rcyl_top,reheat,s.drought_famine]
  have t := s.palet.famine_send a (c.sputter h) (c.crown s h).hi ⊥
    (c.sputter_crown s ⊤) (fun _ => ⊥) (fun _ => by rw [Palet.map_bot,Palet.wr_bot])
  rwa [sup_bot_eq] at t

structure Scorch (a : Coal (c.B.v h)) (b : Coal (R.v h)) : Prop where
  good : b.Good B.rank
  pays : s.drought b ⊤ ≤ s.drought a (c.crown s h).hi
  below {g k : G} (e : g+h=k) (H K) : s.spark (R.mul e) b.ray H K ≤
      s.spark (c.B.mul e) a.ray ((c.crown s g).pull H) ((c.crown s k).pull K)

lemma scorch_reheat {a b : Coal (c.B.v h)} (t : s.palet.Baked (c.crown s h).hi a b) :
    c.Scorch s a (c.reheat b) := by
  refine ⟨t.good.send _, (c.drought_reheat s b).trans ?_, ?_⟩
  · rw [s.drought_famine,s.drought_famine,t.pays _ bot_le]
  · intro g k e H K
    rw [c.spark_reheat s b t.lands,s.spark_flame,s.spark_flame]
    exact t.below _ _ _

lemma hot (g) : s.full.shelf.sal (c.crown s g).hi := by
  rw [Sq.hi,crown,cameo_pull]
  exact s.full.shelf.comap _ (s.full.shelf.map _ (s.full.shelf.top _))

end Coat

namespace Armor

open CategoryTheory.Langlands

variable [ActionRealization.{0}] [RotorKit.{0,0}]
variable (A : Armor) (v : A.View) {R : Graded A.B.N G}

lemma scorch (supply : Spigot.Supply A.B.rank) (c : Coat R) (a : Coal (c.B.v h))
    (ha : a.Good A.B.rank) :
    ∃ b, c.Scorch (A.socket v) a b := by
  obtain ⟨b,t⟩ := A.bake v supply _ (c.hot _ _) a ha
  exact ⟨_,c.scorch_reheat _ t⟩

end Armor
end OAI.NumberTheory.Langlands.LatticeModifications
