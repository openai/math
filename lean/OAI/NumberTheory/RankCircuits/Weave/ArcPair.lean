/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Closures
public import OAI.NumberTheory.RankCircuits.Weave.Arcs
public import OAI.NumberTheory.RankCircuits.Weave.Widen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
variable {s t u : Slot}

theorem arcFlags_self (hs : z.Live s) (X) : z.arcFlags s s X = X := by
  ext1
  rw [z.cut_arcFlags hs le_rfl, z.res_self hs]
  ext; simp [Hom.mem_image]

theorem arcFlags_arcFlags (hs : z.Live s) (ht : t ≤ s) (hu : u ≤ t) (X) :
    z.arcFlags t u (z.arcFlags s t X) = z.arcFlags s u X := by
  ext1
  rw [z.cut_arcFlags (hs.mono ht) hu, z.cut_arcFlags hs ht,
      z.cut_arcFlags hs (hu.trans ht), ←Hom.image_comp, z.res_comp hs ht hu]

variable (hs : z.Live s) (ht : t ≤ s)
include hs ht

theorem over_arcFlags_le (X Y) :
    (z.arcFlags s t X).over (z.arcFlags s t Y) ≤ X.over Y := by
  layer i
  rw [z.cut_arcFlags hs ht, z.cut_arcFlags hs ht]
  exact Hom.leak_image_le ..

theorem d₁_arcFlags_le (X Y) :
    (z.arcFlags s t X).d₁ (z.arcFlags s t Y) ≤ X.d₁ Y :=
  add_le_add (z.over_arcFlags_le hs ht X Y) (z.over_arcFlags_le hs ht Y X)

theorem over_arcFlags_eq (X Y) :
    (z.arcFlags s t X).over Y = X.leak (z.res s t) Y := by
  layer i
  rw [z.cut_arcFlags hs ht]

theorem leak_arcFlags_eq {V : z.C.Obj} (f : z.X t ⟶ₕ V) (X Y) :
    (z.arcFlags s t X).leak f Y = X.leak (f.comp (z.res s t)) Y := by
  layer i
  rw [z.cut_arcFlags hs ht, Hom.image_comp]

theorem leak_arcFlags_le {f : z.X s ⟶ₕ z.X s} {g : z.X t ⟶ₕ z.X t}
    (e : (z.res s t).comp f = g.comp (z.res s t)) (X Y) :
    (z.arcFlags s t X).leak g (z.arcFlags s t Y) ≤ X.leak f Y := by
  rw [z.leak_arcFlags_eq hs ht, ←e]
  layer i
  rw [z.cut_arcFlags hs ht, Hom.image_comp]
  exact Hom.leak_image_le ..

variable {g : Scale} {X : (z.X s).Flag}
open Obj.Flag
attribute [local trop_trigger leak] leak_nonneg

theorem pieced_arcFlags (x : (z.rad s).Pieced g X) :
    (z.rad t).Pieced g (z.arcFlags s t X) := by
  intro i; rtrop [x i,z.leak_arcFlags_le hs ht (z.res_rad hs ht i) X X]

theorem scalarSettled_arcFlags (gd : g ≤ z.d) (x : z.ScalarSettled s g X) :
    z.ScalarSettled t g (z.arcFlags s t X) := by
  intro i m
  have hi : z.Cheap (z.scalar i) := by trop
  rtrop [x i m,z.leak_arcFlags_le hs ht (z.res_ver hs ht hi) X X]

theorem settled_arcFlags (gd : g ≤ z.d) (x : z.Settled s g X) :
    z.Settled t g (z.arcFlags s t X) :=
  ⟨z.pieced_arcFlags hs ht x.pieced,z.scalarSettled_arcFlags hs ht gd x.scalar⟩

omit hs ht


structure ArcPair (s t : Slot) (g : Scale) (X : (z.X s).Flag) (Y : (z.X t).Flag) : Prop where
  res : X.SoftVia g (z.res s t) Y
  widen : Y.SoftVia g (z.widen s t) X

theorem arcPair (hs : z.Live s) (ht : t.RadSub s) (x : (z.rad s).Pieced g X) :
    z.ArcPair s t g X (z.arcFlags s t X) where
  res := by
    apply SoftVia.of_via
    intro i; rw [z.cut_arcFlags hs ht.le]
  widen := by
    rw [SoftVia,z.leak_arcFlags_eq hs ht.le,z.widen_res hs ht]
    exact x.slice _ _

namespace ArcPair

variable {z} {X X' : (z.X s).Flag} {Y Y' : (z.X t).Flag}

theorem d₁ (p : z.ArcPair s t g X Y) (hs : z.Live s) (ht : t.RadSub s) :
    g.Tiny ((z.arcFlags s t X).d₁ Y).val := by
  apply SoftVia.tiny_d₁
  · rw [SoftVia.id_iff, z.over_arcFlags_eq hs ht.le]; exact p.res
  · rw [←z.res_widen hs ht]
    apply p.widen.comp
    apply SoftVia.of_via
    intro i; rw [z.cut_arcFlags hs ht.le]

theorem congr (p : z.ArcPair s t g X Y)
    (sx : g.Tiny (X.d₁ X').val) (sy : g.Tiny (Y.d₁ Y').val) :
    z.ArcPair s t g X' Y' :=
  ⟨p.res.congr sx sy,p.widen.congr sy sx⟩

theorem weaken (p : z.ArcPair s t g X Y) {k : Scale} (e : k ≤ g) :
    z.ArcPair s t k X Y :=
  ⟨p.res.weaken e,p.widen.weaken e⟩

theorem zero : z.ArcPair s t g 0 0 :=
  ⟨.zero,.zero⟩

theorem const (a ma) :
    z.ArcPair s t g ((z.X s).const a ma) ((z.X t).const a ma) :=
  ⟨.const _ _, .const _ _⟩

variable (p : z.ArcPair s t g X Y) (q : z.ArcPair s t g X' Y')
include p

theorem shift (a ma) : z.ArcPair s t g (X.shift a ma) (Y.shift a ma) :=
  ⟨p.res.shift a ma,p.widen.shift a ma⟩

theorem clip (a ma) : z.ArcPair s t g (X.clip a ma) (Y.clip a ma) :=
  ⟨p.res.clip a ma,p.widen.clip a ma⟩

theorem scale {a ma} (m : g.Mod a) : z.ArcPair s t g (X.scale a ma) (Y.scale a ma) :=
  ⟨p.res.scale m,p.widen.scale m⟩

include q

theorem seg (a) : z.ArcPair s t g (X.seg X' a) (Y.seg Y' a) :=
  ⟨p.res.seg q.res a,p.widen.seg q.widen a⟩

theorem inf : z.ArcPair s t g (X ⊓ X') (Y ⊓ Y') :=
  ⟨p.res.inf q.res,p.widen.inf q.widen⟩

theorem sup : z.ArcPair s t g (X ⊔ X') (Y ⊔ Y') :=
  ⟨p.res.sup q.res,p.widen.sup q.widen⟩

theorem add : z.ArcPair s t g (X + X') (Y + Y') :=
  ⟨p.res.plus q.res,p.widen.plus q.widen⟩

end ArcPair
end Station
end OAI.NumberTheory.RankCircuits.Square
