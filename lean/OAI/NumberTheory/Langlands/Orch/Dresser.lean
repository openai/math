module

public import OAI.NumberTheory.Langlands.Orch.Camera

/-!
# Dresser

Data for exhibiting proxies under the camera observations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Orch

open Active Filter
open scoped Ac

variable {A D C E : Ac.{0}} [Tensor A]
  {S : Orch D A} {T : Orch C A} {M J : Type}

/-- Ambient data for the camera. -/
structure Dresser (c : Camera S T M) (F : AF A C) (X : J → E) (i : AF E D) where
  live : J → M → Prop
  wire : J → M → A
  row (x m) : Mor (c.obs m (i (X x))) (F (wire x m))
  ray (x) {m n} (t : c.test m n) : Mor (F (wire x m)) (F (wire x n))

namespace Dresser
variable {c : Camera S T M} {F : AF A C} {X : J → E} {i : AF E D} (d : Dresser c F X i)
  {s : T.Sound} {z : (ActionA.regular A).ModData (T.action s) F}
  (B : z.active.Bank)

/-- Observation in the detector agrees with ambient arrows. -/
def Matches {x y} (v : Mor (i (X x)) (i (X y)))
    (f : ∀ m, Mor (F (d.wire x m)) (F (d.wire y m))) : Prop :=
  ∀ m, d.live x m → d.live y m →
    (c.obs m).map v ≫ₐ d.row y m = d.row x m ≫ₐ f m

abbrev rack : Rack F J M where
  W := d.wire
  live := d.live
  lift {x y} f := ∃ u : Mor (X x) (X y), d.Matches (i.map u) f
  zero x y := ⟨0, fun _ _ _ => by simp⟩
  aid x := ⟨aid _, fun _ _ _ => by simp⟩
  add := by
    rintro x y f g ⟨u,h⟩ ⟨v,k⟩
    refine ⟨u+v, fun m hx hy => ?_⟩
    rw [AF.map_add,AF.map_add,Mor.add_seq,h _ hx hy,k _ hx hy,Mor.seq_add]
  seq := by
    rintro x y w f g t ⟨u,h⟩ ⟨v,k⟩
    refine ⟨u ≫ₐ v, fun m hx hw => ?_⟩
    rw [AF.map_seq,AF.map_seq,Mor.seq_assoc,k _ (t _ hx hw) hw,raₐ% h _ hx (t _ hx hw)]
  of_eq := by
    rintro x y f g ⟨u,h⟩ k
    exact ⟨u, fun m hx hy => by rw [k _ hx hy,h _ hx hy]⟩

/-- Camera and ambient hypotheses. -/
structure Well : Prop where
  clear : c.Clear
  high (x) : ∀ᶠ m in c.high, d.live x m
  good (x m) : d.live x m → c.ok m (i (X x))
  natural (x) {m n} (t : c.test m n) : d.live x m → d.live x n →
    (c.ray t).app (i (X x)) ≫ₐ d.row x n = d.row x m ≫ₐ d.ray x t
  clean (x m) : d.live x m → z.Clean B (d.row x m)

/-- A hook compatible with tests. -/
structure Badge (x) (a) (y) extends Hook B d.rack x a y where
  natural {m n} (t : c.test m n) : d.live x m → d.live x n →
    z.active.wr (d.ray x t) a ≫ₐ hom n = hom m ≫ₐ d.ray y t

variable {d B} {x y w : J} {a b : A}

/-- The detector iso g realizes the badge. -/
def Badge.Realizes (H : d.Badge B x a y) (g : IsoA (S.obj a (i (X x))) (i (X y))) : Prop :=
  ∀ m, d.live x m →
    (c.obs m).map g.hom ≫ₐ d.row y m = (c.bridge m).grow z (d.row x m) a ≫ₐ H.hom m

lemma Badge.Realizes.inv {H : d.Badge B x a y} {g} (h : H.Realizes g) (m) (l : d.live x m) :
    (c.obs m).map g.inv ≫ₐ (c.bridge m).grow z (d.row x m) a = d.row y m ≫ₐ H.inv m := by
  apply ((c.obs m).map_isIso g.hom_isIso).cancel_left.mp
  rw [← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq,
      raₐ% h m l,H.hom_inv m l,Mor.seq_aid]

namespace Well
variable (e : d.Well B)
include e

lemma lit (x) : c.Lit (i (X x)) :=
  (e.high x).mono (e.good x)

lemma ext {f} {u v : Mor (i (X x)) (i (X y))} (h : d.Matches u f) (k : d.Matches v f) :
    u = v :=
  e.clear.sharp u v (e.lit _) (e.lit _) <|
    ((e.high x).and (e.high y)).mono fun m ⟨p,q⟩ =>
      (e.clean y m q).piece.cancel ((h m p q).trans (k m p q).symm)

lemma lift {f} {u : Mor (i (X x)) (i (X y))} (h : d.Matches u f) (k : d.rack.lift f) :
    ∃ r, i.map r = u := by
  obtain ⟨r,g⟩ := k
  exact ⟨r,e.ext g h⟩

lemma realize_at (H : d.Badge B x a y) (m) (l : d.live x m) :
    ∃ v : IsoA (c.obs m (S.obj a (i (X x)))) (c.obs m (i (X y))),
      v.hom ≫ₐ d.row y m = (c.bridge m).grow z (d.row x m) a ≫ₐ H.hom m := by
  let w : IsoA _ _ := ⟨_, _, H.hom_inv m l,H.inv_hom m l⟩
  have k := (H.live m).mp l
  obtain ⟨t,r⟩ := z.switch (e.clean x m l) (e.clean y m k).piece w
    (fun p hp => by
      obtain ⟨_,f⟩ := H.out_ p hp
      exact ⟨_,f m k l⟩)
    (fun q hq => by
      obtain ⟨_,f⟩ := H.in_ q hq
      exact ⟨_,f m l k⟩)
  exact ⟨((c.bridge m).go a _).trans t, by
    erw [IsoA.trans_hom,Mor.seq_assoc,r]; exact (Mor.seq_assoc ..).symm⟩

lemma realize (H : d.Badge B x a y) : ∃ v, H.Realizes v := by
  choose u f using e.realize_at H
  obtain ⟨v,k⟩ := e.clear.lift _ (e.high x)
    (fun m l => e.clear.ok_actor m a _ (e.good x m l))
    (fun m l => e.good y m ((H.live m).mp l))
    u (by
      intro m n t p q
      have pm := (H.live m).mp p
      have qn := (H.live n).mp q
      apply (e.clean y n qn).piece.cancel
      rw [Mor.seq_assoc,f,Mor.seq_assoc,e.natural y t pm qn,raₐ% f]
      rw [raₐ% e.clear.grow_ray z t (e.natural x t p q),H.natural t p q])
  exact ⟨v,fun m l => by rw [k m l, f]⟩

end Well

namespace Badge.Realizes

lemma unit {H : d.Badge B x (tUnit A) y} {g} (h : H.Realizes g) :
    d.Matches (g.inv ≫ₐ (S.unit.app _).hom)
      (fun m => H.inv m ≫ₐ F.map (tRUnit _).hom) := by
  intro m _ l
  rw [AF.map_seq,Mor.seq_assoc,(c.bridge m).grow_unit z,raₐ% h.inv m l]

variable {H : d.Badge B x a y} {g : IsoA _ _} (h : H.Realizes g)
include h

lemma cross {G : d.Badge B x b w} {k} (p : G.Realizes k) (f : Mor a b) :
    d.Matches (g.inv ≫ₐ (S.map f).app _ ≫ₐ k.hom)
      (fun m => H.inv m ≫ₐ z.active.wl _ (F.map f) ≫ₐ G.hom m) := by
  intro m l _
  have l := (H.live m).mpr l
  rw [AF.map_seq,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,p m l,
      raₐ% Bridge.grow_cross, raₐ% h.inv m l]

lemma edge {v} {G : d.Badge B w a v} {k} (p : G.Realizes k)
    {r : Mor (i (X x)) (i (X w))} {f} (r' : d.Matches r f) :
    d.Matches (g.inv ≫ₐ (S.obj a).map r ≫ₐ k.hom)
      (fun m => H.inv m ≫ₐ z.active.wr (f m) a ≫ₐ G.hom m) := by
  intro m l n
  have l := (H.live m).mpr l
  have n := (G.live m).mpr n
  rw [AF.map_seq,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,p m n,
      raₐ% (c.bridge m).grow_obj z (r' m l n), raₐ% h.inv m l]

lemma chain {v} {G : d.Badge B y b v} {k} (p : G.Realizes k)
    {K : d.Badge B x (a ⊗ₒ b) w} {u} (q : K.Realizes u) :
    d.Matches ((((S.obj b).iso g).trans k).inv ≫ₐ ((S.assoc a b).app _).hom ≫ₐ u.hom)
      (fun m => G.inv m ≫ₐ z.active.wr (H.inv m) b ≫ₐ
        F.map (tAssoc _ _ _).hom ≫ₐ K.hom m) := by
  intro m _ l
  have l := (K.live m).mpr l
  have n := (H.live m).mp l
  rw [IsoA.trans_inv,AF.iso_inv,Mor.seq_assoc,AF.map_seq,AF.map_seq,AF.map_seq,
      Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,q m l,
      raₐ% Bridge.grow_assoc,raₐ% (c.bridge m).grow_obj z (h.inv m l),raₐ% p.inv m n]

end Badge.Realizes
end Dresser
end OAI.NumberTheory.Langlands.Orch
