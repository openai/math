module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.TwinLights

/-! # View-side pocket comparison -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
open scoped Ac
open ActionA


variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {y : ActionA E S} {z : (regular S).ModData y F}
  {X Y Z : TriCat.{0}} {I J : Type*}
  {u : Album F X I} {v : Album F Y J}
  {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
  {b : Budget} {price : Price Z}
  {f : AF X.ac Z.ac} {g : AF Y.ac Z.ac}
  {E' : Ac.{0}} {e : AF E E'}

open Pocket

def twirl {U V : S} (d : Stored T A) (r : T.Region) (δ : IsoA U V) :
    AI (left d r U) (left d r V) where
  app o := F.iso ((tRight (wire d r o)).iso δ)
  natural h := A.wl_natural _ h.1

abbrev Eye (u : Album F X I) (i : I) (f : AF X.ac Z.ac)
    (e : AF E E') (w : AF Z.ac E') :=
  AI ((u.view i).seq e) (f.seq w)

variable (m : u.SetUp z d r) {w : AF Z.ac E'} {i : I} (a : Eye u i f e w)

/-- Run on the active pocket. -/
def orbit :
    AI ((left d r (u.wire i)).seq e) ((m.stage.cast.seq f).seq w) :=
  ((m.stage.read i).post e).trans (a.pre m.stage.cast)

/-- Bare reading. -/
def finger :
    IsoA (e (F (u.wire i))) (w (f u.seed)) :=
  (e.iso (u.read i)).trans (a.app _)


-- Reading objects via stage vs album.
set_option backward.isDefEq.respectTransparency false

lemma orbit_unit :
    ((orbit m a).app (unit d r)).hom ≫ₐ w.map (f.map m.chair.hom) =
      e.map (F.map (tRUnit (u.wire i)).hom) ≫ₐ (finger a).hom := by
  have h : (m.stage.run i (tUnit S)).hom ≫ₐ (u.view i).map m.chair.hom =
      F.map (tRUnit (u.wire i)).hom ≫ₐ (u.read i).hom := by
    rw [← m.chair_eq]
    have h0 := (F.iso (tRUnit (u.wire i))).hom_inv_seq
      ((m.stage.run i (tUnit S)).hom ≫ₐ (u.view i).map m.chair.hom)
    rw [← Mor.seq_assoc (F.iso _).inv] at h0
    exact h0.symm
  change (e.map (m.stage.run i (tUnit S)).hom ≫ₐ (a.app _).hom) ≫ₐ (f.seq w).map m.chair.hom = _
  rw [Mor.seq_assoc, ← a.natural]
  change _ ≫ₐ e.map ((u.view i).map _) ≫ₐ _ = _
  rw [← Mor.seq_assoc, ← AF.map_seq, h, AF.map_seq, Mor.seq_assoc]
  rfl

variable {i : I} {j : J}
  (n : v.SetUp z d r)
  (seat : IsoA (f u.seed) (g v.seed))
  (δ : IsoA (u.wire i) (v.wire j))

-- naked hypothesis(twin)
omit [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E] in
lemma eyes (tw : TwinReads f g seat e w (u.view i) (v.view j)
    ((u.read i).symm.trans ((F.iso δ).trans (v.read j)))) :
    ∃ (a : Eye u i f e w) (c : Eye v j g e w),
      (finger a).hom ≫ₐ w.map seat.hom =
        e.map (F.map δ.hom) ≫ₐ (finger c).hom := by
  obtain ⟨a, c, h⟩ := tw
  refine ⟨a,c,?_⟩
  change (e.map (u.read i).hom ≫ₐ (a.app _).hom) ≫ₐ _ = _
  rw [Mor.seq_assoc, h, ← Mor.seq_assoc, ← AF.map_seq, IsoA.trans_hom,
    IsoA.symm_hom, IsoA.hom_inv_seq, IsoA.trans_hom, AF.map_seq, Mor.seq_assoc]
  rfl

def pivot : IsoA (f m.stage.seed) (g n.stage.seed) :=
  (f.iso m.chair).trans (seat.trans (g.iso n.chair).symm)

lemma orbit_pivot {a : Eye u i f e w} {c : Eye v j g e w}
    (h : (finger a).hom ≫ₐ w.map seat.hom =
      e.map (F.map δ.hom) ≫ₐ (finger c).hom) :
    ((orbit m a).app (unit d r)).hom ≫ₐ w.map (pivot m n seat).hom =
      (((twirl d r δ).post e).app (unit d r)).hom ≫ₐ ((orbit n c).app (unit d r)).hom := by
  apply ((w.map_isIso (g.map_isIso n.chair.hom_isIso))).cancel_right.mp
  rw [Mor.seq_assoc, ← AF.map_seq,
    show (pivot m n seat).hom ≫ₐ g.map n.chair.hom =
      f.map m.chair.hom ≫ₐ seat.hom by
        change ((f.map _ ≫ₐ seat.hom ≫ₐ g.map n.chair.inv) ≫ₐ _) = _
        rw [Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.seq_aid]]
  rw [AF.map_seq, ← Mor.seq_assoc, orbit_unit, Mor.seq_assoc, h]
  rw [Mor.seq_assoc _ ((orbit n c).app _).hom, orbit_unit]
  change _ = e.map (F.map (δ.hom ▷ₐ tUnit S)) ≫ₐ _
  simp only [← Mor.seq_assoc, ← AF.map_seq]
  rw [tRUnit_nat]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
