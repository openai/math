module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Reflex

/-! # Echo swelling from start pier to stop pier -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG _root_.CategoryTheory Probe
variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
variable {f : Starlight}

section
variable {r : V.Reindex U}
  {C D : Ac.{0}} {x : C} {y : D} {m : Matinee x y}
  {s : f.Song I → Mor x x} {t : f.Song J → Mor y y}
  {W : AF C (f.E U)} {Z : AF D (f.E V)}
  {u : f.E U} {v : f.E V}
  {p : IsoA (W x) u} {q : IsoA (Z y) v}
  {w : f.A U}

lemma heard (a : IsoA u (f.see U w)) (b : IsoA v (f.slow r (f.see U w)))
    (h : Spots m (W.seq (f.slow r)) Z ((f.slow r).iso p) q
      (b.trans ((f.slow r).iso a).symm).symm)
    (old : ∀ i, W.map (s i) ≫ₐ (p.trans a).hom = (p.trans a).hom ≫ₐ chord i w)
    (new : ∀ i, Z.map (t i) ≫ₐ (q.trans b).hom =
      (q.trans b).hom ≫ₐ chord i (f.run r w)) :
    Echoes (song := s) r m ⟨w,W,p.trans a,old⟩ Z t := by
  obtain ⟨d,h⟩ := h
  refine ⟨(q.trans b).symm,⟨d,?_⟩,fun i => ?_⟩
  · rw [h]
    change (_ ≫ₐ _) = (f.slow r).map (p.hom ≫ₐ a.hom) ≫ₐ _
    rw [AF.map_seq,Mor.seq_assoc, IsoA.trans_hom,IsoA.symm_hom,IsoA.trans_inv,Mor.seq_assoc]
    rfl
  · apply (q.trans b).hom_isIso.cancel_right.mp
    rw [IsoA.symm_hom,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,Mor.seq_assoc,new,
      IsoA.inv_hom_seq]
end

variable [Db.Law]

@[instance_reducible]
def StarFinder.chordate
    {F : Face} {m : f.records I} {c} (a : StarFinder f U F m c)
    {s : (f.bare U F m c).Scope} (i : s.Eye) :
    Harp (U := U) (f.bare U F m c).song :=
  ⟨a.focus.ambient i, a.focus.Γ i.p,a.snapIso _ i.p i.live,
    fun t => Focus.sounds a.sharp t i⟩

namespace Reflex
variable (r : Reflex f U V)
variable [Forge.DialLaw] [DayLaw] [CanvasLaw]
variable [CastLaw] [BareLaw] [Bare.Hand]
variable (a : r.A) (b : r.B) {w : Qty}

lemma echoes (h : r.F.White w) :
    Echoes r.r r.reel (a.chordate (r.start.eye h))
      (b.focus.Γ (r.stop.eye h).p) r.right.song := by
  let i := r.start.eye h
  let j := r.stop.eye h
  let t := Pier.path r.F r.s w
  have d := r.flashes a b t i.live
  exact heard (r := r.r) (m := r.reel) (s := r.left.song) (t := r.right.song)
    (w := a.focus.ambient i)
    (W := a.focus.Γ i.p) (Z := b.focus.Γ j.p)
    (p := a.ready.snap _ i.p i.live)
    (q := b.ready.snap _ j.p j.live)
    (StarFinder.rowIso a.bound _ i.p i.live)
    (StarFinder.rowIso b.bound _ j.p j.live)
    d (a.chordate i).hears (b.chordate j).hears

end Reflex

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
