module

public import OAI.NumberTheory.Langlands.Orch.Camera

/-!
# Composing actor comparisons
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {A C D E : Ac.{0}} {i : AF E D} {o : AF D C}

namespace AF.Link

variable {f f' : AF E E} {g g' : AF D D} {h h' : AF C C}
  {p : Link i i f g} {q : Link o o g h}
  {p' : Link i i f' g'} {q' : Link o o g' h'}

def vcat (p : Link i i f g) (q : Link o o g h) :
    Link (i.seq o) (i.seq o) f h :=
  ⟨(q.cmp.pre i).trans (p.cmp.post o)⟩

lemma vcat_hom (x) : ((p.vcat q).cmp.app x).hom =
    (q.cmp.app (i x)).hom ≫ₐ o.map (p.cmp.app x).hom := rfl

lemma Rel.vcat {α β γ} (a : p.Rel p' α β) (b : q.Rel q' β γ) :
    (p.vcat q).Rel (p'.vcat q') α γ := by
  intro x
  erw [vcat_hom,vcat_hom,raₐ% b (i x),← map_seq,a,map_seq,Mor.seq_assoc,seq_map]

lemma vcat_seq :
    (p.seq p').vcat (q.seq q') = (p.vcat q).seq (p'.vcat q') := by
  refine ext fun x => ?_
  have e := q'.cmp.natural (p.cmp.app x).hom
  dsimp only [seq_map] at e
  erw [vcat_hom,seq_hom,seq_hom,map_seq,seq_hom,vcat_hom,vcat_hom,map_seq,
    Mor.seq_assoc,Mor.seq_assoc,raₐ% e]
  rfl

lemma vcat_id : (id i).vcat (id o) = id (i.seq o) := by
  refine ext fun x => ?_
  change aid _ ≫ₐ o.map (aid _) = aid _
  rw [Mor.aid_seq,map_aid]

end AF.Link
namespace Orch

variable [Tensor A] {P : Orch E A} {S : Orch D A} {T : Orch C A}
  (b : P.Bridge S i)

def Bridge.seq (d : S.Bridge T o) : P.Bridge T (i.seq o) where
  square a := (b.square a).vcat (d.square a)
  map f := (b.map f).vcat (d.map f)
  assoc a a' := AF.Link.vcat_seq ▸ (b.assoc a a').vcat (d.assoc a a')
  unit := AF.Link.vcat_id ▸ b.unit.vcat d.unit

lemma Bridge.seq_go (d : S.Bridge T o) (a x) :
    ((b.seq d).go a x).hom = o.map (b.go a x).hom ≫ₐ (d.go a _).hom := rfl

lemma Camera.pre_ray {M : Type} {c : Camera S T M}
    (k : c.Clear) {m n} (t : c.test m n) (a x) :
    (c.ray t).app (i (P.obj a x)) ≫ₐ ((b.seq (c.bridge n)).go a x).hom =
      ((b.seq (c.bridge m)).go a x).hom ≫ₐ (T.obj a).map ((c.ray t).app (i x)) := by
  rw [Bridge.seq_go,Bridge.seq_go,← raₐ% AT.natural,k.ray_act,Mor.seq_assoc]

end Orch
end OAI.NumberTheory.Langlands
