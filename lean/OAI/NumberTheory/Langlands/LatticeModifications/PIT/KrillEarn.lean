module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Krill
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Factor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter
open scoped Ac

namespace Lamp

variable {B : Bench} {p : Lamp B} {X Y Z : B.N}

private def Produces (p : Lamp B) (f g : B.Arr X Y) :=
  p.eye.map f = p.eye.map g ≫ₐ p.τ.app _

variable {f g : B.Arr X Y}

private lemma Produces.pre (h : Produces p f g) (k : B.Arr Z X) :
    Produces p (k ≫ₐ f) (k ≫ₐ g) := by
  unfold Produces
  rw [Bench.Eye.map_seq, Bench.Eye.map_seq, h, Mor.seq_assoc]

private lemma Produces.post (h : Produces p f g) (k : B.Arr Y Z) :
    Produces p (f ≫ₐ k) (g ≫ₐ k) := by
  have e : p.eye.map k ≫ₐ p.τ.app _ = p.τ.app _ ≫ₐ p.eye.map k :=
    p.τ.natural (p.eye.map k)
  unfold Produces
  rw [Bench.Eye.map_seq, Bench.Eye.map_seq, h, Mor.seq_assoc, Mor.seq_assoc, e]

private lemma Produces.wr (h : Produces p f g) (k : p.Compatible p.τ) (E : B.N) :
    Produces p (B.A.wr f E) (B.A.wr g E) := by
  unfold Produces
  rw [Bench.Eye.map_wr, Bench.Eye.map_wr, h, Active.wr_seq]
  exact congrArg (_ ≫ₐ ·) (k Y E).symm

private lemma Produces.sum {J : Type} [Fintype J] {f g : J → B.Arr X Y}
    (h : ∀ i, Produces p (f i) (g i)) :
    Produces p (∑ i, f i) (∑ i, g i) := by
  unfold Produces Bench.Eye.map
  rw [AF.map_sum, AF.map_sum, Mor.sum_seq]
  exact Finset.sum_congr rfl fun i _ => h i

open Supply
variable {I : Type} {M : Machine I} {i : I} {p q : Lamp (M.bench i)}

private lemma FilteredBy.fire (l : p.FilteredBy q) {a b}
    (f : Mat (M.R i) (M.bench i).A a b)
    (h : ∀ j k, q.eye.map ((f.at j k).arr) = 0) :
    ∃ g : Mat _ _ a b, Produces p (M.fire i f) (M.fire i g) := by
  choose u d using fun j k => l.2 _ (h j k)
  refine ⟨fun j k => Car.mk (u j k),
    .sum fun j => .sum fun k => .pre (.post (.post (.wr (d j k) l.1 _) _) _) _⟩

end Lamp

variable {I D ι : Type} {M : Machine I} {a b : Batch M.N}

lemma Viewer.tau_factor (v : Viewer M) {U : UFrame I} {q : Lamps M}
    (l : ∀ᶠ i in U.f, (v.lamp i).FilteredBy (q i))
    (f : MX M a b)
    (h : ∀ᶠ i in U.f, ∀ j k, (q i).eye.map ((f.val i (v.mask i)).at j k).arr = 0) :
    ∃ g : MX M a b, ∀ᶠ i in U.f, v.map f i = v.map g i ≫ₐ (v.lamp i).τ.app _ := by
  classical
  let Q (i) (g : Mat (M.R i) (M.bench i).A (a i) (b i)) := Lamp.Produces (v.lamp i) (f.fire i (v.mask i)) (M.fire i g)
  refine ⟨fun i _ => Classical.epsilon (Q i),?_⟩
  filter_upwards [l,h] with i d n
  exact Classical.epsilon_spec (show ∃ g, Q i g from d.fire _ n)


variable [Serre.Available.{0}]

lemma Office.pass_tau (o : Office M D) {s : Station I} {x y : Sheet M.N D}
    (rx : o.Rules s x) (ry : o.Rules s y) {f g : MX M x.box y.box}
    (h : (o.lease s).pass false x y g)
    (l : ∀ᶠ i in s.U.f, o.map f i = o.map g i ≫ₐ (o.lamp i).τ.app _) :
    (o.lease s).pass true x y f := by
  let k := air s o.lamp
  let d (i) : Mor (o.obj y.box i) (o.obj y.box i) := (o.lamp i).τ.app _
  have j : (k.fuse.map d).push (o.airRoom s y false) ≤ o.airRoom s y true := by
    change (k.fuse.map d).push (k.fuse.cut (o.room y false)) ≤ _
    rw [← Fuse.cut_push]
    exact (subtle_iff_air ..).mp ry.deep
  have m : o.airMap s f = o.airMap s g ≫ₐ k.fuse.map d :=
    (k.map_congr l).trans (k.fuse.map_seq (o.map g) d)
  rw [rx.pass_true_iff ry, m, Mor.seq_push]
  exact le_trans (Mor.push_mono _ ((rx.pass_false_iff ry _).mp h false)) j

variable [AddCommGroup D]


lemma Office.filters (o : Office M D) (e : Edict M D ι) (q : Lamps M)
    (pad : 0 ≤ e.st.pad) (v : e.head.Valid e.st.F) (guard : e.guard = Guard.any M)
    (a : o.Laws e) (l : ∀ᶠ i in e.st.U.f, (o.lamp i).FilteredBy (q i)) :
    (o.lease e.st).Filters e.st e.head q := by
  intro x y f hx hy m n k
  obtain ⟨g,t⟩ := o.toViewer.tau_factor l f (k.mono fun i x => x _)
  refine o.pass_tau (a.rules (hx.valuable pad v)) (a.rules (hy.valuable pad v)) ?_ t
  refine a.valid.growth x y g hx hy m ?_ ?_
  · rw [Heading.relax,n,sub_self]
    exact v.zero
  · rw [guard]
    exact Guard.ok_any _

theorem krillLaw : KrillLaw where
  shade h := ⟨h.wide.wr, h.factor⟩
  office o := o.filters

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
