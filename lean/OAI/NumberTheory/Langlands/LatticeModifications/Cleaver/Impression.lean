module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Voyage
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Broach

/-! # Slot marking -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Supply Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {v : Arena S M} {p : Duo x y v}

theorem final_context {z : Context M x.P.Yaw}
    (f : z.stamp.Final x.wharf.st)
    {roles}
    (h : PIT.Parcel M x.wharf.st roles z.pre)
    (u : ∀ᶠ i in x.wharf.st.U.f, Disjoint (roles i) (x.wharf.roles i)) :
    z.Global x.edict := by
  refine ⟨⟨f.1, h.free, f.2 _ h.allowed h.usage.spare⟩,
    fun _ k => ⟨?_, f.2 _ k.allowed k.usage.spare⟩⟩
  filter_upwards [h.usage.roles, k.usage.roles, u] with _ a b c
  exact Finset.disjoint_left.mpr fun _ i j => Set.disjoint_left.mp c (a _ i) (b _ j)

theorem final_marked {z : Context M x.P.Yaw}
    (g : z.Global x.edict) (a : x.edict.Packet) :
    PIT.Marked x.wharf.st z.stamp.mark (z.sheet * a.val) :=
  g.toOK.marked_mul a.ok.toParcel (g.use _ a.ok)
variable (u : w.Ready p)
include u

theorem wx_marked (s : w.Seed) (a : x.edict.Packet) :
    PIT.Marked x.wharf.st w.left.mark (w.wx x s a) := by
  refine final_marked (z := ⟨w.left,s.grain.sheet 0⟩) (final_context u.left u.seed ?_) a
  rw [← u.fits.left.uf]
  exact (u.seed_role.and u.fits.left.roles).mono fun _ h => h.1.mono_right h.2

theorem wy_marked (a : y.edict.Packet) :
    PIT.Marked y.wharf.st w.right.mark (w.wy y a) := by
  refine final_marked (z := ⟨w.right,w.satellite.sheet 0⟩)
    (final_context u.right u.satellite ?_) a
  rw [← u.fits.right.uf]
  exact u.fits.right.roles.mono fun _ h => disjoint_compl_left.mono_right h

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
