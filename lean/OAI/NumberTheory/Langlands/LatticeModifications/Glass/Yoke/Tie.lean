module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke.Rowboat
public import OAI.NumberTheory.Langlands.LatticeModifications.EnamelList

/-!
# Crossed batches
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

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

variable (yoke : Yoke X Z)

variable {lT : yoke.c.left.Tickets b (h.restrict yoke.lmem).Seat}
    {rT : yoke.c.right.Tickets b (h.restrict yoke.rmem).Seat}
    {T : X.Tickets b h.Seat}
    {lp : Pitcher (h.restrict yoke.lmem).Seat} {rp : Pitcher (h.restrict yoke.rmem).Seat}
    {p' : Pitcher h.Seat}

def Tied (D : Program)
    (lT : yoke.c.left.Tickets b (h.restrict yoke.lmem).Seat)
    (rT : yoke.c.right.Tickets b (h.restrict yoke.rmem).Seat)
    (T : X.Tickets b h.Seat) :=
  ∀ᶠ i in U.f, ∀ s t g, T i s t g =
    yoke.c.chime b D.H (lT i (h.localize yoke.lmem i s) t g) (rT i (h.localize yoke.rmem i s) t g)

omit [Serre.Available]
lemma tied_vote (vl : Voted D lT lp) (vr : Voted D rT rp)
    (pitchL : ∀ i s a, a ∈ yoke.c.left.A → lp i (h.localize yoke.lmem i s) a = p' i s a)
    (pitchR : ∀ i s a, a ∈ yoke.c.right.A → rp i (h.localize yoke.rmem i s) a = p' i s a)
    (tie : yoke.Tied D lT rT T) :
    Voted D T p' := by
  filter_upwards [tie, vl, vr] with i hi l r s
  exact Cleave.quote (hi s) ((l _).change (pitchL i s)) ((r _).change (pitchR i s))

omit [GenericKit] [VelocityKit] in
private lemma zipper {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
    {A B D : FB C} {W h : ℝ} (e : IsoA (A ⊗ₒ B) D) (hw : 0 ≤ W)
    {I J K : Type} (s : Finset I) (t : Finset J) (u : Finset K)
    {x : I → Sb (win W A)} {y : J → Sb (win W B)} {z : K → Sb (win W D)}
    (hx : ∀ i ∈ s, Killed h (x i).obj) (hy : ∀ j ∈ t, Killed h (y j).obj)
    (a : K → I) (b : K → J)
    (ok : ∀ k ∈ u, a k ∈ s ∧ b k ∈ t)
    (zip : ∀ i ∈ s, ∀ j ∈ t, ∃ k ∈ u, a k = i ∧ b k = j)
    (eq : ∀ k, z k = enamel e h (x (a k)) (y (b k))) :
    u.sup z = enamel e h (s.sup x) (t.sup y) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    rw [eq]
    exact enamel_le e
      (killed_cut_iff.mpr (Finset.sup_le fun i hi => killed_cut_iff.mp (hx i hi)))
      (killed_cut_iff.mpr (Finset.sup_le fun j hj => killed_cut_iff.mp (hy j hj)))
      (Finset.le_sup (ok k hk).1) (Finset.le_sup (ok k hk).2)

  · obtain ⟨l, -, g, el⟩ := enamel_sample e hw s t x y z hx hy (· ∈ u) (by
      intro i hi j hj
      obtain ⟨k, hk, rfl, rfl⟩ := zip i hi j hj
      exact ⟨_, hk, (eq k).symm⟩)
    rw [el]
    exact Finset.sup_le fun k hk => Finset.le_sup (g k hk)

omit [∀ i, Subsingleton (Eval (C i))] in
lemma tied_zip (vl : Voted D lT lp) (vr : Voted D rT rp)
    (tie : yoke.Tied D lT rT T) (w : h.Wave) (c : Cast Z) :
    ∀ᶠ i in U.f, w.batch c T i = (yoke.pairing b).raw v D.H
      ((w.restrict yoke.lmem).batch (c.restrict yoke.lmem) lT)
      ((w.restrict yoke.rmem).batch (c.restrict yoke.rmem) rT) i := by
  filter_upwards [tie, vl, vr] with i hi left right
  unfold Theater.Wave.batch Aerial.Pairing.raw
  refine zipper _ (v.W_pos i).le _ _ _
    (fun s _ => (left s).killed ..) (fun s _ => (right s).killed ..)
    (h.localize yoke.lmem i) (h.localize yoke.rmem i)
    (fun _ hs => ⟨w.localize _ hs, w.localize _ hs⟩)
    (fun _ hu _ => w.zip yoke.lmem yoke.rmem yoke.eq yoke.dis hu) ?_
  intro s
  unfold Theater.Wave.grad
  rw [hi]
  apply congrArg₂ (yoke.c.chime b D.H)
  · have sl : ∀ a ∈ yoke.c.left.A, a.slot ∈ yoke.L :=
      fun _ ha => yoke.west ▸ Finset.mem_image_of_mem _ ha
    exact (left _).same
      (fun _ ha => w.tint_starts _ _ _ (sl _ ha))
      (fun _ ha => w.tint_notes _ _ _ (sl _ ha))

  · have sl : ∀ a ∈ yoke.c.right.A, a.slot ∈ yoke.R :=
      fun _ ha => yoke.east ▸ Finset.mem_image_of_mem _ ha
    exact (right _).same
      (fun _ ha => w.tint_starts _ _ _ (sl _ ha))
      (fun _ ha => w.tint_notes _ _ _ (sl _ ha))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke
