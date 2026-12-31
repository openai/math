module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Boat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Dyad
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {n : ℕ} {J : I → Type} {i : I}
variable {e : Edict M D ι}
variable {l : Launch M D}


abbrev mooring (l : Launch M D) (d) : Seats (l.band d) (fun _ => Unit) :=
  fun _ _ => .refl _

variable {d : D}

lemma sea (w : Boats l e) (d : D) (u) :
    FreeParcel e.st ((l.band d).obj u) := by
  obtain ⟨_,_,a⟩ := w
  exact tiltable (a.parcel _).free _

lemma orbit (w : Boats l e) {t a}
    (b : Band.Washes e.st e.st.Open o.toViewer o.duo l.fee l.q d t a)
    {k} (ge : 3 ≤ k) :
    TestDrive e.st o (l.band d) (mooring l d) t (Band.yaw d a l.fee.yaw) Band.Away k := by
  intro _
  obtain ⟨_,_,h⟩ := w
  obtain ⟨Y,_,f,g,p⟩ := b
  refine ⟨Band.gains Y,_,Band.ops f,late_checks p ge,?_⟩
  exact (dyad _ (h.sound.mono fun _ u => u.1) g).mono fun _ s _ x => s.jump x

variable (x : Sheet M.N D)

lemma orbit_width (u) :
    (((l.band d).wl x).obj u).tag.width = x.tag.width + Band.steps u • l.fee.width := by
  show x.tag.width + (_ + 0) = _
  rw [add_zero]
  rfl

lemma orbit_yaw (u) :
    yaw ((l.band d).wl x) u = Band.yaw d x.tag.yaw l.fee.yaw u := by
  show x.tag.yaw + (Band.steps u • l.fee.yaw + _) = _ + _
  rw [← add_assoc,add_right_comm]
  rfl


lemma orbit_span :
    width ((l.band d).wl x) = x.tag.width := by
  unfold width
  rw [orbit_width]
  simp [Band.steps,level,Fin.tail]

lemma Stationary.spin (v : Stationary e o B) (w : Boats l e) {z}
    (b : o.Washes e.st e.head d z l) {x : Context M D}
    (a : x.OK e.st) (u : x.Use e.st l.all) (lab : e.head.lab x.pre.tag = z)
    (live : ∀ u, Band.Away u → e.head.Live (((l.band d).wl x.sheet).obj u).tag)
    {k} (ge : 3 ≤ k) : o.gapFee e.st ((l.band d).wl x.sheet) k := by
  refine v.test (r := mooring l d) (sea w d) ?_ a (fun _ => afloat u _) live ?_
  · exact fun _ _ _ _ _ _ h => (h (Subsingleton.elim ..)).elim
  · rw [orbit_span, funext (orbit_yaw x.sheet)]
    rw [← Context.tag] at lab
    refine orbit w (b _ _ a.marked.approaches.supports lab ?_) ge
    intro p away
    rw [← orbit_width (d := d) x.sheet, ← orbit_yaw]
    exact live p away

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
