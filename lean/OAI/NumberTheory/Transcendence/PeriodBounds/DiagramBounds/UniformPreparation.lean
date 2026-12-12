module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticEvaluation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FiniteLevel
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ModeLayout

/-!
# Geometric computation, at fixed parameters, on an entire Season at once

For *Arithmetic estimates* K.iii (arithmetic preparation), propagating comparisons at any one
phase through the arithmetic specialization.

A RecoveryOrders uses a Season (and we state separately the desired promises on that
Season), and supplies the page-dependent mode register.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Presentation
open scoped Alphabet unitInterval Topology

variable [OperatorBounds] [Stabilize.{1,1}] [Digit]
  {A : Arena} (G : Glow A) (F : ThermalInput) (S : Mask (Safe F.C.mood))

structure RecoveryOrders where
  season : G.Season F (Dome F.C S)
  mode : ℕ → Reg F.ι
  sheet (n : ℕ) (X : Type) [Alphabet X] (t : ℝ) : Dome F.C S (F.page n X)

namespace RecoveryOrders

variable {G F S} (r : RecoveryOrders G F S)
  {X Y : Type} [Alphabet X] [Alphabet Y]

abbrev Cast (_r : RecoveryOrders G F S) := G.Cast F (Dome F.C S)

abbrev K (n : ℕ) : ArithmeticPlans F.ι := ⟨F.k, pageLen F.B n, r.mode n⟩

abbrev Acts (P : SeedTable) := ∀ n, (r.K n).GateEvaluation P (ArithmeticPlans.Action F.C)

abbrev table (n : ℕ) (X : Type) [Alphabet X] (p : Pile) :=
  F.page n X ◇ ((r.K n).modes p).safe F.C.mood

def serve {P : SeedTable} (g : r.Acts P) {p : Pile} (a : SeedTree P X p) (n : ℕ) :
    AuxiliaryCompletion F.C S (r.table n X p) :=
  AuxiliaryCompletion.put S ((r.K n).dine F.C (g n) a)

/-- The constant mode factor. -/
def restful (n : ℕ) (p : Pile) : AuxiliaryCompletion F.C S (((r.K n).modes p).safe F.C.mood) :=
  AuxiliaryCompletion.o F.C S _

/-- At each cast, serve tracks some player, with resting modes. -/
def Tracks {P : SeedTable} (g : r.Acts P) {p : Pile}
    (a : SeedTree P X p) (x : G X) (e : r.Cast → ℝ) : Prop :=
  ∃ b : ∀ c : r.Cast, Dome F.C S (F.page c.n X),
    r.season.Plays x b ∧ ∀ c,
      dist (r.serve g a c.n) ((b c).val ⊠ r.restful c.n p) ≤ e c

@[simp] def dress (n : ℕ) :
    {X : Type} → [Alphabet X] → SeedExpr X → Dome F.C S (F.page n X)
  | _, _, @SeedExpr.tile (_) _ (_) t => r.sheet n _ (max t 0)
  | _, _, @SeedExpr.tensor (_) _ _ (_) (_) a b =>
    run (F.zipG n _ _) (dress n a ⊠ dress n b)
  | _, _, @SeedExpr.perm (_) _ _ (_) (_) e a =>
    run (F.mapG n e) (dress n a)

variable [∀ i, WSpace (Dome F.C S i)]

structure Hot : Prop where
  promises : r.season.FiniteCompatibility r.sheet
  sheet (n : ℕ) (X : Type) [Alphabet X] {t : ℝ} (ht : 0 ≤ t) :
    (r.sheet n X t).val = AuxiliaryCompletion.put S (F.C.ghz (F.page n X) 0 (F.k * t))

variable {r} (h : r.Hot) {P : SeedTable} {g : r.Acts P} {p q : Pile}

include h in
theorem Hot.dress_val (n : ℕ) (e : SeedExpr X) :
    (r.dress n e).val = AuxiliaryCompletion.put S ((r.K n).warm F.C e) := by
  induction e with
  | tile =>
    rw [dress, h.sheet _ _ (le_max_right _ _), ArithmeticPlans.warm_tile]
  | tensor _ _ ih ij =>
    erw [dress, CoreState.val_run, CoreState.val_pack, ih, ij,
      ArithmeticPlans.warm_tensor, AuxiliaryCompletion.put_run, AuxiliaryCompletion.put_pack]
    rfl
  | perm _ _ ih =>
    erw [dress, CoreState.val_run, ih, ArithmeticPlans.warm_perm, AuxiliaryCompletion.put_run]
    rfl

include h in
theorem Hot.plays_dress (e : SeedExpr X) :
    r.season.Plays (e.eval G) (fun c => r.dress c.n e) := by
  induction e with
  | tile =>
    simp only [SeedExpr.eval, dress]
    exact h.promises.tile _ (le_max_right ..)
  | tensor _ _ ih ij =>
    simp only [SeedExpr.eval, dress]
    exact h.promises.prod ih ij
  | perm _ _ ih =>
    simp only [SeedExpr.eval, dress]
    exact h.promises.gate _ ih

include h in
theorem Hot.serve_known (g : r.Acts P) (p : Pile) (e : SeedExpr X) (n : ℕ) :
    r.serve g (.known p e) n = (r.dress n e).val ⊠ r.restful n p := by
  erw [serve, ArithmeticPlans.dine_known, AuxiliaryCompletion.put_pack, h.dress_val]
  rfl

include h in
lemma Hot.known (g : r.Acts P) (p : Pile) (e : SeedExpr X) :
    r.Tracks g (.known p e) (e.eval G) (fun _ => 0) :=
  ⟨_, h.plays_dress e, fun _ => by rw [h.serve_known, dist_self]⟩

namespace Tracks

variable {a : SeedTree P X p} {x : G X} {e d : r.Cast → ℝ}

omit [∀ i, WSpace (Dome F.C S i)] in
lemma mono (hx : r.Tracks g a x e) (he : ∀ c, e c ≤ d c) : r.Tracks g a x d :=
  let ⟨_, hb, hm⟩ := hx; ⟨_, hb, fun c => (hm c).trans (he c)⟩

omit [∀ i, WSpace (Dome F.C S i)] in
lemma nonneg (hx : r.Tracks g a x e) (c : r.Cast) : 0 ≤ e c :=
  let ⟨_, _, hm⟩ := hx; dist_nonneg.trans (hm c)

include h

lemma perm (hx : r.Tracks g a x e) (f : X ≃ Y) :
    r.Tracks g (.perm f a) (run f x) e := by
  obtain ⟨_, ha, he⟩ := hx
  refine ⟨_, h.promises.gate f ha, fun c => ?_⟩
  erw [serve, ArithmeticPlans.dine_perm, AuxiliaryCompletion.put_run, CoreState.val_run,
    ← (r.K c.n).send_pack f, dist_run]
  exact he c

lemma blend {b : SeedTree P X p} {y : G X} (hx : r.Tracks g a x e) (hy : r.Tracks g b y e)
    (t : I) : r.Tracks g (.blend t a b) (chord x y t) e := by
  obtain ⟨_, ha, he⟩ := hx
  obtain ⟨_, hb, hf⟩ := hy
  refine ⟨_, h.promises.chord_lim ha hb t, fun c => ?_⟩
  erw [serve, ArithmeticPlans.dine_blend, AuxiliaryCompletion.put_chord, CoreState.val_chord,
    pack_chord_right]
  exact (dist_chord_le ..).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (he c) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (hf c) t.2.1)).trans (le_of_eq (by ring)))

lemma tensor {b : SeedTree P Y q} {y : G Y}
    (hx : r.Tracks g a x e) (hy : r.Tracks g b y d) :
    r.Tracks g (.tensor a b) (x ⊠ y) (fun c => e c + d c) := by
  obtain ⟨_, ha, he⟩ := hx
  obtain ⟨_, hb, hf⟩ := hy
  refine ⟨_, h.promises.prod ha hb, fun c => ?_⟩
  have hr : r.restful c.n (.join p q) = r.restful c.n p ⊠ r.restful c.n q := AuxiliaryCompletion.o_pair
  erw [serve, ArithmeticPlans.dine_tensor, AuxiliaryCompletion.put_run, AuxiliaryCompletion.put_pack,
    CoreState.val_run, CoreState.val_pack, hr,
    ← (r.K c.n).join_pack (p := p) (q := q), dist_run]
  exact (dist_pack_le ..).trans (add_le_add (he c) (hf c))

end Tracks
end RecoveryOrders
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
