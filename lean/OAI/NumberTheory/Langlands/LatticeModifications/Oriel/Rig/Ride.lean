module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Cloudless

/-! # Rig and sky at one corner -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false

namespace Rig

variable (r : Rig t U F a m b s c z d)

variable (w : (x.scene U F m).seed.Obj) {y : ℚ} (hy : 0 ≤ y)


structure Ride (E : Ac.{0}) [Abel E] [Measured E] where
  H : AF r.metal.C.triCat.ac E
  h : r.metal.price.Zeroth H
  q : σ → ℚ
  path : (corner r.j H q).Path (C := (x.venue U c F m).C.triCat) r.tabloid.h

variable {E : Ac.{0}} [Abel E] [Measured E]


abbrev obj := ((x.scene U F m).gen c).post r.tabloid.h

variable [CastLaw] [Service] [PackLaw]

lemma green {q} (p : XP.Live F a (r.total w q) y) :
    Green r.metal ((sight r.j q).map (r.edge w hy)) :=
  r.clear w hy (r.atPoint q)
    (r.k.bino_at r.backed.life.polished.toProduction.toStocked w _ p)

namespace Ride

variable {r} (o : r.Ride E)

abbrev sky := corner r.j o.H o.q

lemma bright (p : Sunny F (r.total w o.q)) :
    o.sky.Bright (r.obj.obj w) := by
  obtain ⟨l,h,g⟩ := r.sunny_total w p
  refine ⟨l,h,(corner_lit r.j o.h ..).mpr ?_⟩
  exact fun _ e => (r.green w le_rfl (sunny_zero r.pos (g _ e))).2.1

abbrev range := (o.sky.map 0 (r.edge w hy)).range


abbrev Cheap := Affordable o.sky (C := (x.venue U c F m).C.triCat)
  r.tabloid.h (((x.scene U F m).gen c).obj w) (o.range w hy)

lemma lift (p : r.Weather w y o.q) (g : o.Cheap w hy) :
    ∃ (B : (x.venue U c F m).C.Obj) (f : B ⟶ ((x.scene U F m).gen c).obj w),
      Wh t U F a m c z w y f := by
  obtain ⟨l,h,p⟩ := p.grows
  obtain ⟨_,_,f⟩ := accept r.billed r.V r.j o.h o.q o.path h
    (fun i e => r.green w hy (p i e)) g
  exact ⟨_,_,hy,f⟩

end Ride
end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
