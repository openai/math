module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Aurora
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Muse
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Rowlock

/-!
# Literal Skiff, at a global auxiliary, through emission
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter PIT _root_.CategoryTheory DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I J : Type}
    {x : Lot K I} {y : Lot K J}
    {D : Type} {v : Skiff I D}

abbrev _root_.OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.byBase (v : Skiff I D) (π : J → I) : Skiff J D :=
  ⟨v.w ∘ π, v.width, v.yaw⟩

namespace Lot

def Knit (x : Lot K I) (X : I → K) : Prop :=
  ∃ c, ∀ᶠ i in x.U.f, (x.M.bench i).rank (x.wires i (X i)) ≤ c

variable {X Y : I → K}

abbrev Knit.aux (h : x.Knit X) : x.hedge.thread :=
  ⟨fun i => x.wires i (X i),h⟩

abbrev Knit.seed (h : x.Knit X) (t : v.Trim x.hedge) : x.core.V :=
  ⟨v.grain X,t.usage,t.width,h⟩

abbrev Ply (x : Lot K I) (X Y : I → K) := ∀ i, (x.rod i).wire (X i) (Y i)
def On (x : Lot K I) {X Y} (f : x.Ply X Y) : Prop :=
  ∀ᶠ i in x.U.f, (x.M.bench i).s.Supports (x.hedge.region i) (f i)
abbrev arrow (v : Skiff I D) (o : x.hedge.Open)
    (f : x.Ply X Y) (hf : x.On f) :
    x.Arrow (v.grain X) (v.grain Y) :=
  ⟨Shoot.fromWire _ _ _ rfl f,o.fromWire _ hf⟩

end Lot

namespace Projector.Gusset

variable [Serre.Available.{0}]
    [AddCommGroup D] {e : D → Prop}
    {ι : Type} {L : Lab ι} {m : Seal.Mode}
    {A : Screen x e L} {B : Screen y e L}
    {F : (A.sec m).C ⟶ (B.sec m).C}
    {b : x.U.Branch y.U} {P : Projector x y b}
    (p : P.Gusset m A B F)
    (t : v.Trim x.hedge) (u : (v.byBase b.base).Trim y.hedge)
    {X Y : I → K}

abbrev χ (h : x.Knit X) (h' : y.Knit (X ∘ b.base)) :
    F.h.obj (t.beam (A.gen m) h.aux) ≅ u.beam (B.gen m) h'.aux :=
  p.chi (h.seed t,v.yaw)

abbrev send (h : x.Knit X) (h' : y.Knit (X ∘ b.base))
    {Z} (a : t.beam (A.gen m) h.aux ⟶ Z) :
    u.beam (B.gen m) h'.aux ⟶ F.h.obj Z :=
  (p.χ t u h h').inv ≫ F.h.map a

theorem natural
    (h : x.Knit X) (k : x.Knit Y)
    (h' : y.Knit (X ∘ b.base)) (k' : y.Knit (Y ∘ b.base))
    (o : x.hedge.Open) (o' : y.hedge.Open)
    (r : Rivet (B.gen m))
    (f : x.Ply X Y) (hf : x.On f)
    (g : y.Ply (X ∘ b.base) (Y ∘ b.base)) (hg : y.On g)
    (rel : P.scope.WireRel X Y f g) :
    (p.χ t u h h').inv ≫ F.h.map (t.ply o (A.gen m) h.aux k.aux f hf) =
      u.ply o' (B.gen m) h'.aux k'.aux g hg ≫ (p.χ t u k k').inv := by
  let a : y.Ply (X ∘ b.base) (X ∘ b.base) := fun _ => aid _
  have ha : y.On a := Eventually.of_forall fun i => Stored.supports_aid ..
  let sale : P.Sale (Lot.arrow v o f hf) :=
    ⟨a,(Lot.arrow (v.byBase b.base) o' a ha).legal,Lot.arrow (v.byBase b.base) o' g hg,
     rel.sail (c := (v.grain X).atom) (d := (v.grain Y).atom) (fun _ => rfl)⟩
  have q :
      u.ply o' (B.gen m) h'.aux h'.aux a ha ≫
      (p.χ t u h h').inv ≫ F.h.map (t.ply o (A.gen m) h.aux k.aux f hf) ≫
      (p.χ t u k k').hom =
      u.ply o' (B.gen m) h'.aux k'.aux g hg :=
    p.carry.commute (rawShot x e v.yaw (h.seed t) (k.seed t) (Lot.arrow v o f hf)) sale
  rw [← q,u.ply_id o' r h'.aux a ha (Eventually.of_forall fun _ => rfl)]
  simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem send_ply
    (h : x.Knit X) (k : x.Knit Y)
    (h' : y.Knit (X ∘ b.base)) (k' : y.Knit (Y ∘ b.base))
    (o : x.hedge.Open) (o' : y.hedge.Open)
    (r : Rivet (B.gen m))
    (f : x.Ply X Y) (hf : x.On f)
    (g : y.Ply (X ∘ b.base) (Y ∘ b.base)) (hg : y.On g)
    (rel : P.scope.WireRel X Y f g)
    {Z} (a : t.beam (A.gen m) k.aux ⟶ Z) :
    p.send t u h h' (t.ply o (A.gen m) h.aux k.aux f hf ≫ a) =
      u.ply o' (B.gen m) h'.aux k'.aux g hg ≫ p.send t u k k' a := by
  unfold send
  rw [Functor.map_comp, ← Category.assoc,
    natural p t u h k h' k' o o' r f hf g hg rel, Category.assoc]
variable {p}

theorem Sharp.ply
    {R : ∀ j, (y.rod j).B.Flint (y.rod j).wires}
    {r : ∀ j, (y.rod j).B.S.Region}
    (sharp : p.Sharp)
    (aurora : P.scope.Aurora R r)
    (h : x.Knit X) (k : x.Knit Y)
    (h' : y.Knit (X ∘ b.base)) (k' : y.Knit (Y ∘ b.base))
    (o' : y.hedge.Open)
    {f g : y.Ply (X ∘ b.base) (Y ∘ b.base)}
    (hf : y.On f) (hg : y.On g)
    (daily : Daily y R r (X ∘ b.base) (Y ∘ b.base) f g)
    {Z} (a : t.beam (A.gen m) k.aux ⟶ Z)
    {w} (hw : w ∈ L.tube) (cut : ℝ) :
    let q := (B.sec m).P.price w
    q.readIm q.Z cut (u.ply o' (B.gen m) h'.aux k'.aux f hf ≫ p.send t u k k' a) =
    q.readIm q.Z cut (u.ply o' (B.gen m) h'.aux k'.aux g hg ≫ p.send t u k k' a) := by
  obtain ⟨tw,shine⟩ := shines_of_aurora aurora (v.grain X) (v.grain Y)
    (fun _ => rfl) daily (Lot.arrow (v.byBase b.base) o' f hf)
    (Lot.arrow (v.byBase b.base) o' g hg) (fun _ => rfl) (fun _ => rfl)
  exact sharp tw v.yaw (h.seed t) (k.seed t) _ _ shine a hw cut

end Projector.Gusset
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
