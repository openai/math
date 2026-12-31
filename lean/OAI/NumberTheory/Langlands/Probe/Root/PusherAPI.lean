module

public import OAI.NumberTheory.Langlands.Probe.Root.Pusher
public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.Price.CompareDefs

/-!
# Root pricing descent seam
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe.Root

open _root_.CategoryTheory DG

variable [SeedAPI] {d : ℕ} {T : DGCat.{0}} [Stable T]

abbrev Pusher.mill (U : Pusher d T) : rootCat d T ⥤ rootCat d T :=
  (harvest d T).h ⋙ U.up

/-- Coarse estimates to use the descent criterion. -/
structure Viable (U : Pusher d T) (Q : Price (rootCat d T)) (P : Cuts T.triCat)
    (k : ℝ) : Prop where
  upper {p X} : Q.High p X → ∀ y, P.High (p-k) (cell X y)
  lower {p X} : Q.Low p X → ∀ y, P.Low (p+k) (cell X y)
  saves {p} {X : fieldCat d T} :
    (∀ j : ℤ, 0 ≤ j → j ≤ d → P.Low p (cell X (pt j))) → Q.Low (p+k) (U.up.obj X)
  stable {p X} : Q.Low p X → Q.Low p (U.mill.obj X)

class PusherAPI [SeedAPI] : Prop where
  exists_up (d : ℕ) (T : DGCat.{0}) [Stable T] : Nonempty (Pusher d T)
  enh {d : ℕ} {T : DGCat.{0}} [Stable T] (U : Pusher d T) :
    ∃ G : Enh (cat ℤ (dims d) T) (cat ℤ (dims d) T), G.h = U.mill
  desc {d : ℕ} {T : DGCat.{0}} [Stable T] {U : Pusher d T} {Q P k} :
    Viable U Q P k → ∃ V : Price (fieldCat d T), V.Display Q U.up

end OAI.NumberTheory.Langlands.Probe.Root
