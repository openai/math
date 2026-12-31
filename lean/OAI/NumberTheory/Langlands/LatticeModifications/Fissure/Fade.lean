module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Drop
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spinner

/-! # Dropped mixed receipt versus fuller one -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : PIT.Station I} {w : Qty} {m : I → Supply.Marker}

variable {X Y : ∀ i, (p i).C} {U V W : ∀ i, Sb (X i)}

theorem Beq.trans (a : Beq s p m U V) (b : Beq s p m V W) :
    Beq s p m U W :=
  ⟨a.1.routed b.1,b.2.routed a.2⟩

theorem Beq.map (a : Beq s p m U V) (f : ∀ i, Mor (X i) (Y i)) :
    Beq s p m (fun i => (f i).push (U i)) (fun i => (f i).push (V i)) :=
  ⟨a.1.along_push f,a.2.along_push f⟩

theorem Beq.slide (a : Beq s p m U V) (e : ∀ᶠ i in s.U.f, V i = W i) :
    Beq s p m U W :=
  ⟨Tendsto.congr' (show _ =ᶠ[_] _ from e.mono fun _ h => by simp only [h]) a.1,
    Tendsto.congr' (show _ =ᶠ[_] _ from e.mono fun _ h => by simp only [h]) a.2⟩

def road (p : Lamps M) (D C : I → Tokens) {E} (g : Coins M E) (i : I) :=
  (p i).eye.map (put M i (D i) (E i) (C i) (g i))

variable {P : Plate p} {B : Kite.Provider M}
variable {D C E : I → Tokens} {g : Coins M E}
variable {r t : ∀ i, Slip M i}

theorem Drop.vanish (e : Drop s m D C g)
    (a : Anchor s p B) (d : Mark s w D m) :
    PIT.Small s p m (fun i => (road p D C g i).range.quot) :=
  ((a.clears g e.credit).mark d e.fits e.join).2

theorem Drop.fade (e : Drop s m D C g)
    (a : Anchor s p B) (h : Protected s B w P)
    (d : Mark s w D m) (c : Mark s w C m)
    (sd : RoleSpare s.U D) (sc : RoleSpare s.U C)
    (rr : Auth s C r) (tt : Auth s D t) :
    Beq s p m (fun i => P.signed i (C i) (r i))
      (fun i => (road p D C g i).push (P.signed i (D i) (t i))) := by
  refine ⟨?_, h.tight.put a.full d c sd sc ?_ g tt rr⟩
  · have rr' : Auth s (crowd D E) r := by
      filter_upwards [e.join, rr] with i z v
      simpa only [crowd,z] using v
    apply Tendsto.congr' _ (h.covers g e.credit D m d sd e.fits _ _ tt rr')
    filter_upwards [e.join] with i z
    rw [z]
    rfl
  · filter_upwards [e.fits.disj, e.join] with i z k
    exact CatWords.add ⟨z,k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
