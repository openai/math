module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Accounts
import OAI.NumberTheory.Langlands.ChartTransport

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open scoped Ac
open Dust
set_option autoImplicit false

variable {K N P : Ac.{0}} [Tensor K] [Tensor N] [Tensor P]
variable {m : Mill K Badge} {G : TFun K N}
variable (g : Chart m G) (J : TFun N P)

open TFun
local notation "τ" => Chart.Transport.map g J

section
variable {J}
variable {X Y Z : N}

private theorem left {Y' : P} {q : Mor (J Y) Y'} {f : Mor X Y}
    {f' : Mor (J X) Y'} (h : J.Matches (aid _) q f f') :
    J.map f ≫ₐ q = f' := h.eq.trans (Mor.aid_seq _)

private theorem right {X' : P} {p : Mor (J X) X'} {f : Mor X Y}
    {f' : Mor X' (J Y)} (h : J.Matches p (aid _) f f') :
    p ≫ₐ f' = J.map f := h.eq.symm.trans (Mor.seq_aid _)

private theorem mult_pair {f : Mor (X ⊗ₒ Y) Z} {f' : Mor (J X ⊗ₒ J Y) (J Z)}
    (h : J.Matches (J.pairWire (aid _) (aid _)) (aid _) f f') :
    f' = (J.mul ..).hom ≫ₐ J.map f := by
  rw [← right h,pairWire,tMap_aid,Mor.seq_aid,IsoA.hom_inv_seq]

private theorem pages {α : Type} {b : Book N α} {u m}
    (h : b.Sends (Book.mk (fun A => J (b.v A)) u m) J (fun _ => aid _)) :
    Book.mk (fun A => J (b.v A)) u m = b.map J := by
  have e : u = J.unit.hom ≫ₐ J.map b.unit := by
    rw [← right h.unit,IsoA.hom_inv_seq]
  exact congrArg₂ (Book.mk _) e
    (funext fun A => funext fun B => funext fun C => mult_pair (h.mul A B C))

private theorem project {f : Mor X (Y ⊗ₒ Z)} {f' : Mor (J X) (J Y ⊗ₒ J Z)}
    (h : J.Matches (aid _) (J.pairWire (aid _) (aid _)) f f') :
    f' = J.map f ≫ₐ (J.mul ..).inv := by
  rw [← left h,pairWire,tMap_aid,Mor.seq_aid]

private theorem fresh_pair (f : Mor X (bip Y Y ⊗ₒ X)) (f' : Mor (J X) (bip (J Y) (J Y) ⊗ₒ J X))
    (h : J.Matches (aid _) (J.pairWire (J.bipWire (aid _) (aid _)) (aid _)) f f') :
    Spigot.mk _ f' =
      ((Spigot.mk _ f).map J.toSTFun).post (J.bipIso ..).hom := by
  unfold Spigot.post Spigot.map
  rw [← left h,pairWire,bipWire,bip.map_aid,Mor.seq_aid,← Mor.seq_assoc]

end

private theorem upgrade {v : Weave N Badge} {w : Weave P Badge}
    {x : v.toMill.Link w.toMill J} {y} (s : v.Sends w x y) (A : Badges) :
    J.Matches (x.base A) (y _) (v.ordinary A) (w.ordinary A) :=
  (Matches.sumLift fun _ => (Matches.runit J (x.base A)).inv.seq
    (s.mill.carrier.unit.wl _)).seq (s.retract _)

theorem accounts : Accounts g J where
  book := pages (τ).book
  ordinary A := (left (upgrade J (τ).weave A)).symm.trans (Mor.seq_aid _)
  mult c d e := mult_pair ((τ).weave.mult c d e)
  coord c i := project ((τ).weave.coord c i)
  carrier := pages (τ).mill.carrier
  spin H j := fresh_pair _ _ ((τ).mill.spin H j)
  column c :=
    ⟨(τ).link.cellCol c, (τ).link.row c.A c.G c.G, (τ).mill.col .., (τ).mill.row ..,
     left ((τ).weave.inc c), right ((τ).weave.retract c),
     ((τ).link.d fun _ _ _ => (τ).mill.emit ..),
     left ((τ).col c).down, right ((τ).col c).up⟩

theorem chart_valid {A} (v : g.Valid A) : (g.map J).Valid A := v.map J

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
