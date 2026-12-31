module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Resonant
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Stall
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Solo

/-!
# Tight coverage coordinates slot predictions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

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

open Crystal

variable {k : ℕ}

omit [Serre.Available] in
lemma snug_up {X : Role U r} (b : Audio f C P v) (s : Tint)
    {x y : (X.aerial b).Frames v} {T} {h} (hp : X.snug b s x T h)
    (le : ∀ᶠ i in U.f, x i ≤ y i) : X.snug b s y T h := by
  intro ε he
  filter_upwards [le, hp ε he] with i hxy hi p hp
  exact (gap_anti_right hxy _).trans (hi p hp)

lemma snug_for [U.CI] {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}
    (g : X.Rich b N) {z} (hz : z ∈ wing N.cone) (s : Tint) (h) :
    ∃ x, ((X.aerial b).sound v).Shows x (X.board b N s z h) ∧
      X.snug b s x (X.jobs v N z) h := by
  obtain ⟨x, e, p⟩ := (X.sales b s).covers_iff.mp (g.sold hz s h).covers
  refine ⟨x, e, ?_⟩
  simp only [SaleBook.Fits, SaleBook.miss_le] at p
  exact p

variable {X : Role U r} {b : Audio f C P v} {N : Stand r.v {k}}

omit [Serre.Available] in
lemma snug_jobs (e : k ∈ X.A.slots) (s : Tint)
    (x : (X.aerial b).Frames v) (z h) :
    X.snug b s x (X.jobs v N z) h ↔ ∀ a, X.Resides (N.atSlot (one k)) a →
      X.hit b (N.atSlot (one k)) s x a ((N.atSlot (one k)).tower v.width (only z)) h := by
  rw [← snug_bay, bay_tower]
  unfold jobs
  conv_lhs => rw [← stand_only N, Plinth.stand_jobs r X.A _ e]
  rfl

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

lemma ready_slot [U.CI] (chip : r.Chisel U (r.ReelTest U f)) (ok : S.OkLie)
    (h : X.Stall N) (g : X.Rich b N) :
    X.Ready b N := by
  have e : k ∈ X.A.slots := h.slots.ge (by simp)
  refine ready_of_chord g (fun w hw y hy s a d ha hd eq t u => ?_)
  obtain ⟨x, ex, px⟩ := snug_for g (N.goodCone.toWing hw) s t
  obtain ⟨r', er, pr⟩ := snug_for g (N.goodCone.toWing hy) s u
  refine (g.sold (N.goodCone.toWing (N.goodCone.convex hw hy ha.le hd.le eq)) s _).le
    (Capsule.Snug.paid ?_ _ (ex.sup er))
  refine (snug_jobs e ..).mpr (fun i hi => ?_)
  have gate := (chip _ _ (h.good (one k)) v.width (.of_forall v.width_pos)).gate _
    (X.reel b _ s (x ⊔ r') _ h.active h.slots (hi.valid (h.good _) ok))
  exact gate.chord (only_cone.mpr hw) (only_cone.mpr hy)
    ((snug_jobs e ..).mp (snug_up b s px (.of_forall fun _ => le_sup_left)) i hi)
    ((snug_jobs e ..).mp (snug_up b s pr (.of_forall fun _ => le_sup_right)) i hi)
    ha.le hd.le eq

lemma sold_germ [U.CI] (chip : r.Chisel U (r.ReelTest U f)) (ok : S.OkLie)
    (h : X.Stall N) (g : X.Rich b N) {z} (hz : z ∈ N.cone)
    {radius : I → ℝ} (hr : ∀ᶠ i in U.f, 0 < radius i) (s : Tint) (t) :
    X.Sold b s
      (X.bay (N.atSlot (one k)) ((N.atSlot (one k)).germs v.width (only z) radius))
      t (X.board b N s z t) := by
  have e : k ∈ X.A.slots := h.slots.ge (by simp)
  have sub : X.bay (N.atSlot (one k)) ((N.atSlot (one k)).germs v.width (only z) radius) ⊆
      X.jobs v N z := by
    have he : X.jobs v N z =
        X.bay (N.atSlot (one k)) ((N.atSlot (one k)).tower v.width (only z)) := by
      rw [bay_tower]
      unfold jobs
      conv_lhs => rw [← stand_only N, Plinth.stand_jobs r X.A _ e]
      rfl
    rw [he]
    rintro p ⟨a, hk, b, g⟩
    exact ⟨a, hk, b, Plinth.germs_subset _ _ _ _ _ g⟩
  have sold := g.sold (N.goodCone.toWing hz) s t
  intro u hu x
  rw [sold u hu x]
  refine ⟨fun c => c.subdomain (U.sees_mono sub), fun cover => ?_⟩
  obtain ⟨y, ey, py⟩ := (X.sales b s).covers_iff.mp cover
  refine Capsule.Snug.paid ?_ _ ey
  refine (snug_jobs e ..).mpr (fun i hi =>
    (chip _ _ (h.good (one k)) v.width (.of_forall v.width_pos)).holes _
    (X.reel b _ s y _ h.active h.slots (hi.valid (h.good _) ok))
    _ (only_cone.mpr hz) _ hr (t-u) ((snug_bay ..).mp ?_ i hi))
  simp only [SaleBook.Fits, SaleBook.miss_le] at py
  exact py

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
