module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Parley
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera

/-! # Rules for building the comparison -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply FullTest Licence Pair.Illum
open scoped Ac

-- Avoid expensive instance search.
private lemma mono_map_iso {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) {x y : C} (f : x ⟶ y) [IsIso f] : Mono (F.map f) := inferInstance

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {m : Seal.Mode} {Y : Mint P.heart}

namespace Relay

variable {x y z : Point P m Y} {b : Bool}

def inflate (r : Relay b x y) : Relay true x y :=
  { r with cross := fun j h => (r.cross j h).inflate }

variable [Gear.Gels]

def trans (r : Relay b x y) (s : Relay b y z) : Relay b x z where
  width := r.width.trans s.width
  rank := r.rank.trans s.rank
  live j h := r.live j (s.live j h)
  raw j h := r.raw j (s.live j h) ≪≫ s.raw j h
  cross j h := (r.cross j _).trans (s.cross j h)
  saves j h := by
    rw [Iso.trans_hom, Functor.map_comp]
    have := mono_map_iso Y.up (r.raw j (s.live j h)).hom
    intro X t
    exact Saves.trans (r.saves j (s.live j h)) (s.saves j h) t
  enhanced e := by
    obtain ⟨i,gi,wi⟩ := r.enhanced (s.rank.trans e)
    obtain ⟨k,gk,wk⟩ := s.enhanced e
    refine ⟨i ≪≫ k, gi.trans gk, fun j h => ?_⟩
    rw [Iso.trans_hom, NatTrans.comp_app, Category.assoc, wk, ← Category.assoc,
        wi, Category.assoc, Iso.trans_hom, Functor.map_comp]

/-- General backward step. Travel against a raw crossing. -/
def backward (width : x.width = y.width) (rank : x.rank = y.rank)
    (live : ∀ j, x.live j → y.live j)
    (raw : ∀ j, x.live j → (deposit P (x.bill j) ≅ deposit P (y.bill j)))
    (cross : ∀ j h, Cross P b _ _ (raw j h))
    (saves : ∀ j h, Saves x.seen y.seen (P.earned m j) (x.frame j h).hom
      (y.frame j (live j h)).hom (Y.up.map (raw j h).hom))
    (enhanced : x.rank = 1 → ∃ i, x.gear.Gel y.gear i ∧ ∀ j h,
      i.hom.app (P.earned m j) ≫ (y.frame j (live j h)).hom =
        (x.frame j h).hom ≫ Y.up.map (raw j h).hom) :
    Relay b y x where
  width := width.symm
  rank := rank.symm
  live := live
  raw j h := (raw j h).symm
  cross j h := (cross j h).symm
  saves j h := Saves.symm (i := Y.up.mapIso (raw j h)) (saves j h)
  enhanced e := by
    obtain ⟨i,g,w⟩ := enhanced e
    refine ⟨i.symm, g.symm, fun j h => ?_⟩
    rw [← cancel_epi (i.hom.app (P.earned m j)), ← Category.assoc]
    simp [← Category.assoc, w j h]
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Y.up.map_id, Category.comp_id]

def reverse (r : Relay b x y) (l : ∀ j, x.live j → y.live j) : Relay b y x :=
  backward r.width r.rank l (fun j h => r.raw j (l j h)) (fun j h => r.cross j (l j h))
    (fun j h => r.saves j (l j h)) fun e => by
      obtain ⟨i,g,p⟩ := r.enhanced (r.rank.symm.trans e)
      exact ⟨i,g,fun j h => p j (l j h)⟩

/-- Horizontal step. Keep sheet and rank; may enlarge domain. -/
def prepend (r : Relay b y z)
    (g : Gear (P.A.sec m).C Y.metal.C) (dom : P.V → Prop)
    (f : ∀ j, dom j → (g.h.obj (P.earned m j) ≅ Y.up.obj (deposit P (y.bill j))))
    (l : ∀ j, y.live j → dom j)
    (s : ∀ j h, Saves g.h y.seen (P.earned m j) (f j (l j h)).hom (y.frame j h).hom (𝟙 _))
    (e : y.rank = 1 → ∃ i, g.Gel y.gear i ∧ ∀ j h,
      i.hom.app (P.earned m j) ≫ (y.frame j h).hom = (f j (l j h)).hom) :
    Relay b ⟨y.sheet, y.rank, dom, g, f⟩ z where
  width := r.width
  rank := r.rank
  live j h := l j (r.live j h)
  raw := r.raw
  cross := r.cross
  saves j h := by
    rw [← Category.id_comp (Y.up.map _)]
    exact Saves.trans (s j (r.live j h)) (r.saves j h)
  enhanced hz := by
    obtain ⟨i,a,p⟩ := e (r.rank.trans hz)
    obtain ⟨k,b,q⟩ := r.enhanced hz
    refine ⟨i ≪≫ k, a.trans b, fun j h => ?_⟩
    rw [Iso.trans_hom, NatTrans.comp_app, Category.assoc, q, ← Category.assoc, p]

end Relay

private lemma stamp_width {a b : RollSheet P} (w : a.tag.width = b.tag.width) (j) :
    (stamp P j a).tag.width = (stamp P j b).tag.width :=
  congrArg ((P.bill.context (P.key j)).sheet.tag.width + ·) w

lemma relay_live_of_width {a b : RollSheet P} (w : a.tag.width = b.tag.width) (j) :
    P.bill.edict.head.Live (stamp P j a).tag → P.bill.edict.head.Live (stamp P j b).tag := by
  unfold Heading.Live
  rw [stamp_width w]
  exact id

variable [Gear.Gels] {b : Bool}

/-- Backward step when the crossing comes from a beaten arrow.
Use foil certificates at all positions live on the source side. -/
lemma Relay.of_foil (x y : Point P m Y)
    (width : x.width = y.width) (rank : x.rank = y.rank)
    (live : ∀ j, x.live j → y.live j)
    (a : ∀ j, x.live j → Amber P b (x.bill j))
    (d : ∀ j, y.live j → Amber P b (y.bill j))
    (f : ∀ j, deposit P (x.bill j) ⟶ deposit P (y.bill j))
    (g : ∀ j, MX P.M (x.bill j).box (y.bill j).box)
    (step : ∀ j, x.live j → Foil P.U (g j) ∧
      f j = P.bill.reader.map _ _ (g j) ∧ IsIso (f j))
    (i : x.seen ≅ y.seen) (gel : x.gear.Gel y.gear i)
    (square : ∀ j h, i.hom.app (P.earned m j) ≫ (y.frame j (live j h)).hom =
      (x.frame j h).hom ≫ Y.up.map (f j)) :
    Nonempty (Relay b y x) := by
  refine ⟨backward width rank live (fun j h => have := (step j h).2.2; asIso (f j))
    ?_ ?_ (fun _ => ⟨i,gel,square⟩)⟩
  · exact fun j h => .step (a j h) (d j (live j h)) (stamp_width width j)
      (g j) (step j h).1 (step j h).2.1.symm
  · intro j h
    have := (step j h).2.2
    have := mono_map_iso Y.up (f j)
    intro X t
    exact Saves.of_iso i (square j h) t

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
