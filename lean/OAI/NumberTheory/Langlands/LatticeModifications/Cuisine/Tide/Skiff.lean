module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Paths through Bridge. Skiff tracks coherent Swells at fixed nominal width and mass.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}
variable {q : Qty} {w : I → Qty} {d : I → Marker} {c : ℝ}
variable {a : Batch x.M.N} {b : Batch y.M.N}
variable {a' : Batch x.M.N} {b' : Batch y.M.N}
variable {B : Bight x y} (G : Bridge B) (X : Geo x) (Y : Geo y)

abbrev Value (x : Lot K I) := meal x.U x.v.lamp
abbrev Chest (x : Lot K I) := Recipe x.U x.v.lamp

variable {r : Chest x Z} {r' : Chest y Z}
variable {W W' : Qty → Prop}


namespace Bridge

theorem liftIso {i : IsoA (Value x a) (Value x a')}
    (ha : Sound x a) (ha' : Sound x a') {s t}
    (hs : G.link a b s) (ht : G.link a' b' t)
    {f : Tape x.M a a'} (hf : mealMap x.U x.v.lamp f = i.hom) :
    ∃ (j : IsoA (Value y b) (Value y b))
      (k : IsoA (Value y b) (Value y b'))
      (u : Tape y.M b b) (v : Tape y.M b b'),
      mealMap y.U y.v.lamp u = j.hom ∧ mealMap y.U y.v.lamp v = k.hom ∧
      Clinks B.L B.R s t i.hom (j.symm.trans k).hom := by
  obtain ⟨u,v,j,hu,h⟩ := G.lift ha ha' hs ht f
  rw [hf] at h
  have c : (j.inv ≫ₐ mealMap y.U y.v.lamp v).IsIso := by
    apply G.right.faithful_one.of_map_isIso
    refine Mor.IsIso.of_seq_right ?_ s.hom_isIso
    rw [← h]
    exact (B.L.map_isIso i.hom_isIso).seq t.hom_isIso
  exact ⟨j,(c.of_seq_right j.inv_isIso).iso,u,v,hu,rfl,h⟩

theorem current
    (p : Batch x.M.N → Prop) (p' : Batch y.M.N → Prop)
    (sound : ∀ a, p a → Sound x a)
    (move : ∀ {a b s}, p a → G.link a b s → p' b)
    {i} (w : Current x.hedge.st x.v.lamp False p a a' i)
    {s t} (hs : G.link a b s) (ht : G.link a' b' t) :
    ∃ j, Current y.hedge.st y.v.lamp False p' b b' j ∧
      Clinks B.L B.R s t i.hom j.hom := by
  refine Route.cross B.L B.R G.link (fun a h => G.full (sound a h)) ?_ w hs ht
  rintro _ _ ha ha' _ ⟨f,hf,_⟩ _ _ _ _ sv tv
  obtain ⟨j,k,u,v,hu,hv,h⟩ := G.liftIso (sound _ ha) (sound _ ha') sv tv hf
  have p := move ha sv
  exact ⟨j.symm.trans k, .trans (.symm (.edge p p ⟨u,hu,False.elim⟩))
    (.edge p (move ha' tv) ⟨v,hv,False.elim⟩), h⟩

end Bridge

abbrev Carrier (x : Lot K I) (q c) (a : Batch x.M.N) :=
  ∃ w d, Ship x q a w d c

def Rails (x : Lot K I) (q c) (a a' : Batch x.M.N) :=
  ∃ w d w' d', Ship x q a w d c ∧ Ship x q a' w' d' c ∧ (∀ᶠ i in x.U.f, w i ≤ w' i)

/-- Zigzag at common width and mass with annual cues ordered on the hops. -/
abbrev Skiff (x : Lot K I) (q c) :=
  Route (Value x) (fun a b f => Rails x q c a b ∧ ∃ g, mealMap x.U x.v.lamp g = f) (Carrier x q c)

def Moored (x : Lot K I) :=
  ∀ {q a w d c}, Ship x q a w d c → 0 < c →
    ∃ t : Buoy I K, t.Valid x ∧ t.fare = q ∧ ∃ i, Skiff x q c (t.batch x) a i

omit [Serre.Available] in
lemma Rails.refl (p : Carrier x q c a) : Rails x q c a a := by
  obtain ⟨_,_,p⟩ := p
  exact ⟨_,_,_,_,p,p,.of_forall fun _ => le_rfl⟩

lemma Skiff.refl (p : Carrier x q c a) : Skiff x q c a a (.refl _) :=
  .edge p p ⟨.refl p,(fun _ => Mat.id _ _ _),gm_id x a⟩

theorem Bridge.skiff {i} (w : Skiff x q c a a' i)
    {s t} (hs : G.link a b s) (ht : G.link a' b' t) :
    ∃ j, Skiff y q (c * X.rate Y q) b b' j ∧ Clinks B.L B.R s t i.hom j.hom := by
  refine Route.cross B.L B.R G.link ?_ ?_ w hs ht
  · rintro a ⟨_,_,p⟩
    exact G.full (X.sound p)
  rintro _ _ _ _ _ ⟨⟨_,_,_,_,u,v,e⟩,f,hf⟩ _ _ _ _ su tv
  obtain ⟨j,k,g,h,hg,hh,r⟩ := G.liftIso (X.sound u) (X.sound v) su tv hf
  have u' := G.ship X Y u su
  have v' := G.ship X Y v tv
  have p : Carrier y q _ _ := ⟨_,_,u'⟩
  exact ⟨j.symm.trans k, .trans (.symm (.edge p p ⟨.refl p,g,hg⟩))
    (.edge p ⟨_,_,v'⟩ ⟨⟨_,_,_,_,u',v',G.follow.tendsto.eventually e⟩,h,hh⟩), r⟩

variable [GeneralizedBooleanAlgebra Z]

theorem Live.skiff (h : Live x.hedge.st r W) (wh : W q) {i} (w : Skiff x q c a a' i)
    (z) : i.hom.push (r.k q a z) = r.k q a' z := by
  obtain ⟨_,earn,_⟩ := h
  refine Route.push (fun a => r.k q a z) ?_ w
  rintro a b _ _ j ⟨⟨_,_,_,_,u,v,e⟩,f,hf⟩
  exact congrFun (revenue_eq ((revenue_push j).mp (earn.earns wh u))
    (earn.earns wh v) (by
      intro z
      have k := earn.sends wh u wh v le_rfl e f z
      rwa [hf] at k)) z


end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
