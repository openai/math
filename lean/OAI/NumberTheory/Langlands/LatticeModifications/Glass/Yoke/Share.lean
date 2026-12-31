module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Rectangle.Palette

/-!
# Composing board readiness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Crystal

variable [U.CI] {X : Role U r} (s : Yoke X Z)
  (b : Audio f C P v) (N : Stand r.v Z)

abbrev pairing := s.c.pairing b s.apart

omit [Serre.Available] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] [U.CI] in
lemma rectangle (z : Depth S Z) (t : Tint) :
    Capsule.Rectangle (s.c.left.play b t) (s.c.right.play b t) (X.play b t) U
      (s.pairing b)
      (s.c.left.jobs v (s.left N) (s.projL z))
      (s.c.right.jobs v (s.right N) (s.projR z))
      (X.jobs v N z) :=
  s.c.rectangle b s.apart (fun _ _ _ _ => s.jobs N _ _) t

variable (hl : s.c.left.Ready b (s.left N)) (hr : s.c.right.Ready b (s.right N))

local notation "L" => s.c.left.board b (s.left N)
local notation "Rr" => s.c.right.board b (s.right N)

include hl hr

private lemma sell {z : Depth S Z} (hz : z ∈ wing N.cone) (t : Tint) (h : ℝ) :
    X.Sold b t (X.jobs v N z) h
      ((s.pairing b).duo (L t (s.projL z)) (Rr t (s.projR z)) h) := by
  have pl := proj_wing s.lmem hz
  have pr := proj_wing s.rmem hz
  have tl := hl.track pl t
  have tr := hr.track pr t
  rcases le_total h 0 with hn | hn
  · rw [(s.pairing b).duo_silence tl tr hn]
    exact (X.surface b t).forms_free (fun _ _ => hn)
  · rw [(s.pairing b).duo_nonneg hn]
    exact (s.rectangle b N z t).sell _ hn
      (tl.film hn le_rfl) (hl.rich.sold pl t h)
      (tr.film hn le_rfl) (hr.rich.sold pr t h)

lemma duo {z : Depth S Z} (hz : z ∈ wing N.cone) (t : Tint) :
    X.board b N t z =
      (s.pairing b).duo (L t (s.projL z)) (Rr t (s.projR z)) := by
  funext h
  exact Surface.Forms.env (s.sell b N hl hr hz t h)

lemma ready : X.Ready b N := by
  refine Role.ready_of_chord (Role.rich_of_core ?_) ?_
  · exact fun z hz t h => ⟨_, Surface.Forms.covers
      (s.sell b N hl hr (N.goodCone.toWing hz) t h)⟩
  intro x hx y hy t a d ha hd he u w
  have xx := N.goodCone.toWing hx
  have yy := N.goodCone.toWing hy
  have zz := N.goodCone.toWing (N.goodCone.convex hx hy ha.le hd.le he)
  have xl := proj_wing s.lmem xx
  have xr := proj_wing s.rmem xx
  have yl := proj_wing s.lmem yy
  have yr := proj_wing s.rmem yy
  rw [s.duo b N hl hr zz, s.duo b N hl hr xx, s.duo b N hl hr yy]
  exact (s.pairing b).chord
    (hl.track (proj_wing s.lmem zz) t) (hl.track xl t) (hl.track yl t)
    (hr.track (proj_wing s.rmem zz) t) (hr.track xr t) (hr.track yr t) ha hd he
    (fun _ _ => (hl.outline t).chord xl yl _ _ ha.le hd.le he)
    (fun _ _ => (hr.outline t).chord xr yr _ _ ha.le hd.le he) u w

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke
