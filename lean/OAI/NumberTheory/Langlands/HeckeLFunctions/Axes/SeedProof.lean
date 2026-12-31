module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Seed
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Slot
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Seed criterion implies mixed probes

Any actor can be extended with both wire seeds simultaneously. All
lift challenges there reduce to finite-word challenges by principal
differences (no uniform finite-support condition).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Pairing Forms Shadow CategoryTheory Filter Topology Jet
open scoped Ac

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
  {X : Axes K n}

namespace Seed

open Analysis.Langlands

variable {d : ℕ} {U V : X.Seed d}
variable {S T : CommAlgCat.{0} k}

theorem token_map (k : S ⟶ T) (f : U.R ⟶ S) (g : V.R ⟶ S) :
    Square.map (Phi.map k) (U.token V f g) = U.token V (f ≫ k) (g ≫ k) := by
  simp only [token,cash,map_sub,map_sum,map_nsmul,Square.map_sq,point,map_add,Phi.map_comp]

variable (h : X.Law) (hr : X.Room) (sp : Disjoint U.w.rows V.w.rows)
include h hr sp

private def fee (C : X.Colors) (i) (v : S →ₐ[k] X.d.R) (e : Trop k S) :=
  (Reading.fixed v).price (C.meter i) |e|

private theorem jam {a : X.Actor} {t} (ha : a.Rich)
    {f : U.R ⟶ a.slot t} {g : V.R ⟶ a.slot t}
    (hf : ∀ x, a.act (a.inc t (f x)) = X.F.put U.w (U.op x))
    (hg : ∀ x, a.act (a.inc t (g x)) = X.F.put V.w (V.op x))
    {E : Trop k (a.slot t)}
    (hl : Phi.SquareLift (U.token V f g) E) :
    ∃ j : Jam U V, ∀ C i, j.price C i |j.D| =
      fee C i (a.act.comp (a.inc t).hom) E := by
  obtain ⟨b,s,s',m,l⟩ := h.padded hr sp t
  let w := U.w.pair _ s'
  have so := h.good.toSound
  choose op put using fun x : a.slot t =>
    so.exists_put w (x := a.act (a.inc t x)) (X.d.mono m x.prop)
  refine ⟨⟨a.slot t,ha.good h t, f,g,b,l,s,s', a.act.comp (a.inc t).hom, op, put,
    ?_, ?_, fun _ => a.rat _, E, hl⟩, fun C i => rfl⟩
  · intro x
    apply so.inj w
    rw [put, hf]
    exact ((so.pair _ _ s' (U.op x) (aid _)).trans
      (by rw [so.aid,mul_one])).symm
  · intro x
    apply so.inj w
    rw [put, hg]
    symm
    refine (so.pair _ _ s' (aid _) (V.op x ⊗ₐ aid _)).trans ?_
    rw [so.pair, so.aid, so.aid, mul_one, one_mul]

theorem jam_from [Points.HeightAPI k]
    {a : X.Actor} (ha : a.Rich)
    {f : U.R ⟶ a.R} {g : V.R ⟶ a.R}
    (hf : ∀ x, a.act (f x) = X.F.put U.w (U.op x))
    (hg : ∀ x, a.act (g x) = X.F.put V.w (V.op x))
    {D : Trop k a.R} (hl : Phi.SquareLift (U.token V f g) D) :
    ∃ j : Jam U V, ∀ {C : X.Colors}, C.Valid → ∀ i,
      j.price C i |j.D| = C.fee a i |D| := by
  classical
  let s := U.w.rows ∪ V.w.rows
  let f₁ : U.R ⟶ a.slot s := a.restrict f (fun x => by
    rw [hf]; exact X.d.mono Finset.subset_union_left (h.good.mem ..))
  let g₁ : V.R ⟶ a.slot s := a.restrict g (fun x => by
    rw [hg]; exact X.d.mono Finset.subset_union_right (h.good.mem ..))
  obtain ⟨t,st,E,hE,m⟩ := Actor.descend ha h (x := U.token V f₁ g₁)
    (D := D) (by rw [token_map]; exact hl)
  rw [token_map] at hE
  obtain ⟨j,hj⟩ := jam h hr sp ha (f := f₁ ≫ a.along st) (g := g₁ ≫ a.along st)
    hf hg hE
  refine ⟨j, fun {C} c i => (hj C i).trans ?_⟩
  let := c.regular i
  let := c.carries i
  have ok : (Reading.fixed a.act).OK (C.meter i) :=
    Reading.ok_fixed fun x => c.rat i (a.rat x)
  exact (ok.price_comp _ |E|).trans (by rw [Trop.map_abs,m])

end Seed

variable [Points.HeightAPI k]

theorem Colors.Seeds.mixed {C : X.Colors} {m : Metering K} (hs : C.Seeds m)
    (h : X.Law) (hr : X.Room) (hc : C.Valid) :
    C.Mixed m := by
  intro t a δ ε hd he
  obtain ⟨U,V,s,r,d,e⟩ := hs t hd he
  let α := h.axisAct t.i U.ρ s.rat
  let β := h.axisAct t.j V.ρ r.rat
  have pa x : α x = _ := s.place x
  have pb x : β x = _ := r.place x
  obtain ⟨b,f,g,o,w,mf,mg⟩ := h.house_pair a (ρ := α) (σ := β)
    (fun _ => h.axis_rat _ (s.rat _)) (fun _ => h.axis_rat _ (r.rat _))
    (fun x => by rw [pa]; exact h.good.mem ..)
    (fun x => by rw [pb]; exact h.good.mem ..) d
  refine ⟨b, U.point V f g, o, fun l p => ⟨_,_,rfl,?_,?_⟩, fun D hD => ?_⟩
  · exact ⟨_,U.ρ,f,_,⟨s.rat,1,fun x => by rw [X.d.move_one]; exact mf x⟩,
      rfl,s.remainder l p⟩
  · exact ⟨_,V.ρ,g,_,⟨r.rat,1,fun x => by rw [X.d.move_one]; exact mg x⟩,
      rfl,r.remainder l p⟩
  obtain ⟨j,hj⟩ := Seed.jam_from h hr d w (fun x => (mf x).trans (pa x))
    (fun x => (mg x).trans (pb x)) hD
  rw [← hj hc, ← hj hc]
  exact e j

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
