/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Silhouette
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Across

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


/-- Families of radial isomorphisms. -/
structure Projected (z : Archive) (f : ∀ s, (z.main.X s).Aut) : Prop where
  legal : Legal f
  across {s t : Slot} : s.Good gS → t.Good gS → t ≤ s →
    Pas.Across (z.main.res s t) (f s) (f t)

namespace Projected

variable {f : ∀ s, (z.main.X s).Aut}

omit [PlaceAPI] in
theorem act (p : Projected z f) {A} (h : Silhouette z A) :
    Silhouette z (fun s => f s • A s) :=
  h.move p.legal (fun hs ht e => p.across hs ht e)

variable (F : Cab z)

theorem mast (k) : Projected z (fun s => F.torch.mast s k) where
  legal := by legal
  across hs _ h := (Pas.link_res z (by trop) h).mast ..

theorem gun (k) : Projected z (fun s => F.torch.gun s k) where
  legal := by legal
  across hs _ h := (Pas.link_res z (by trop) h).gun ..

theorem swing {m} (x : Pas.HP z.Spect (HFin m)) (w) :
    Projected z (fun s => F.torch.swing s x w) where
  legal := by legal
  across hs _ h := (Pas.link_res z (by trop) h).swing ..

theorem glide (w) : Projected z (fun s => F.glide s w) :=
  swing ..

end Projected

theorem Cab.project_move (F : Cab z) {p : HParam} (hp : NS p) (w) :
    Silhouette z (fun s => F.move s w p) :=
  (Projected.glide F w).act (F.silhouette_lamp hp)
