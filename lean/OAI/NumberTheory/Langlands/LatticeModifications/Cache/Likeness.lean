module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Friendly

/-!
# Candidate for the source at one packet, on the fee-bounded part

Used in slot activation during Vertical Descent (Paper 5). The target
comparison may be prescribed using any through arrow represented in the
smaller X-layout; here the only arrows used are the positive-slot axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory DG PIT Shuttle Supply Emission

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

namespace Perch

variable (h : Perch x U F G m)

def Inlay (V : h.X.Obj → Prop) : Prop := ∀ v, V (h.Xgen v)

variable {h} {V : h.X.Obj → Prop}

abbrev Inlay.seed (i : h.Inlay V) (v : h.seed) : (h.X.full V).Obj := ⟨h.Xgen v, i v⟩

end Perch

namespace Trolley

variable {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {V : h.X.Obj → Prop}
    {t : Trolley h M} {n : Nick M h.X h.Y} {p : h.tX.Packet}
    {L : (h.X.full V).Obj ⥤ h.Y.Obj}

namespace Friendly

abbrev y (f : t.Friendly n p) (v) (hv : t.HotX v p) :=
  (Stand.gen h.ey U G m).obj (t.inY v p (f.lease v hv).here)

/-- Identification at hot seeds with the same Y landing vertex as the lease.
This will be used when `L` is “first apply effective Γ, then launch onto Y”. -/
structure Likeness (f : t.Friendly n p) (i : h.Inlay V)
    (L : (h.X.full V).Obj ⥤ h.Y.Obj) where
  pin (v) (hv : t.HotX v p) : L.obj (i.seed v) ≅ f.y v hv
  edge {v w} (hv : t.HotX v p) (hw : t.HotX w p)
      (e : h.Edge v w) (g : i.seed v ⟶ i.seed w)
      (r : h.hedgeY.Arrow (t.landY v p) (t.landY w p)) :
    (h.X.ι V).h.map g = h.Xmove e →
    r.shoot = Freight.toll (h.drive e p p (.id _ _)) t.sat →
    L.map g ≫ (pin w hw).hom = (pin v hv).hom ≫ Stand.mapGrain h.ey U G m
      (f.lease v hv).here (f.lease w hw).here r

/-- The comparison matches up at specified hot X. -/
def Likeness.Hits {f : t.Friendly n p} {i : h.Inlay V}
    (l : f.Likeness i L) (s : L ≅ (h.X.ι V).h ⋙ n.src.h) (v) (hv : t.HotX v p) : Prop :=
  s.hom.app (i.seed v) ≫ (f.lease v hv).iso.hom = (l.pin v hv).hom

end Friendly
end Trolley

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
