module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesStudio
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Hears

/-!
# Uniform fiber tools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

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

open Crystal Station

variable (X : Role U r) (b : Audio f C P v) {k : ℕ}
  (N : Plinth r.v k)
  (s : Tint) (x : (X.aerial b).Frames v) (a : ArchFiber S I)

def Role.snug (s : Tint) (x : (X.aerial b).Frames v) (L : Set (Σ i, X.sites i)) (h : ℝ) :=
  (X.play b s).Snug v L h x

def Role.hit (R : N.Regions) : ℝ → Prop :=
  X.snug b s x (a.restrict r X.A k R)

omit [Serre.Available] in
lemma Role.reel (h : X.active) (hk : X.A.slots = {k}) (ha : a.Valid U X.A) :
    r.ReelTest U f k N (X.hit b N s x a) := by
  let t := r.tip (-s)
  refine .tape b.has ⟨t.x, t.lens, t.s, t.s0, X.d, f.gears S.chassis, P, X.A, X.t,
    X.valid.tip _, ?_, hk, X.play_valid b s, v, x, a, ha, ?_⟩
  · intro hn
    exact ⟨(h hn).fast, (h hn).compact, (h hn).strict, (h hn).spread⟩
  · funext R H
    change X.snug b s x (a.restrict r X.A k R) H =
      (X.sales b s).Fits x (a.restrict r X.A k R) H
    simp only [SaleBook.Fits, SaleBook.miss_le]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
