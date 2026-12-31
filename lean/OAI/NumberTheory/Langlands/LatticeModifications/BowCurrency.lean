module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rod
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Expanse.Entry
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Greenery
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Margin

/-! # Redeeming ray edges -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG PIT Emission Studio Supply

set_option backward.isDefEq.lazyProjDelta false

private lemma money {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {B : Playbill M D ι} {Y : Mint B.reader.heart} {p : B.PrintFrame Y}
    (l : B.Laser Y p)
    {x y z} (d : B.seeds.edge y z) (n : B.seeds.edge x z)
    {a : B.Multiplier x y} (r : B.Ray a)
    (s : B.Ray (B.grove.mx _ d))
    (e : B.grove.mx _ n = a.seq (B.grove.mx _ d)) :
    B.act Y p a ≫ (B.studio.shadow Y).map d =
      (B.studio.shadow Y).map n := by
  rw [← l.edge, ← l.edge, e]
  exact (l.seq r s).symm

namespace Pair.Illum.Focus

variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

omit [Db.Law] in
private lemma represents {x y : O.fol.hedge.Plot} {p : O.D}
    {a : O.fol.bill.Multiplier (x,p) (y,p)}
    (r : O.fol.bill.Ray a)
    (h : ∀ᶠ i in U.f, x.val.year i ≤ y.val.year i) :
    ∃ m : O.bands.edge x y, O.fol.bill.grove.mx _ (O.across p m) = a := by
  let s : Shoot ((f.years I).machine m) x.val y.val :=
    fun i => (a.val i ()).at () ()
  have legal : O.fol.hedge.Legal s :=
    ⟨h,Filter.Eventually.mono r.1 fun _ t => t () () (), .of_forall (fun _ => trivial)⟩
  let w : O.fol.hedge.grove.edge x y := ⟨s,legal⟩
  exact ⟨w,rfl⟩

lemma exchange {g : Focus O} {i : g.Window}
    (G : O.fol.bill.grove.Green O.gen)
    (l : O.fol.bill.Laser g.gauge.ink (g.printOn i)) :
    O.Change := by
  obtain ⟨T,k,t⟩ := G.turnip
  intro p x y a r
  obtain ⟨z,w,u,h⟩ := Hedge.margin G.soil G.basic t (a := x) (b := y) r.2.2
  have s := l.facet.native (O.across p w) ⟨rfl,u.width.le⟩
  obtain ⟨m,f⟩ := represents (r.seq s) h
  exact ⟨_,w,m,(k p).unit w u,s,f⟩

lemma coupons {g : Focus O} {i : g.Window}
    (h : O.Change)
    (l : O.fol.bill.Laser g.gauge.ink (g.printOn i)) {v} :
    (g.withRays i v).Coupons O.L O.c := by
  rintro ⟨x,p⟩ ⟨y,q⟩ (e|⟨a,r⟩)
  · exact .inl ⟨e,rfl⟩
  have pq : p = q := r.2.1
  subst q
  obtain ⟨z,w,m,u,s,f⟩ := h p r
  exact .inr ⟨_,_,_,u,money l _ _ r s f⟩

end Pair.Illum.Focus
end OAI.NumberTheory.Langlands.LatticeModifications
