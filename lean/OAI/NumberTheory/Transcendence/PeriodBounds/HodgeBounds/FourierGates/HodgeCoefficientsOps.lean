module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficients
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Extension through amplification at the tail

‘ConvexCost’ placements: at finite stages group the spectators with
the last factors. Two naturality identities in that grouping
(`BentMap`) suffice for extension, including compatibility
with tensor.

Adapted from Supply.Stack, Focus and Whole (association shuffles).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Supply

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι}

namespace Pitch.Stock
variable {c : Pitch F} {s r u : c.Stock} {A B X Y : Safe F.C.mood}

variable {t v : s.Tray}

/-- Enlarge tray t to v at a tail. -/
def forPad (h : t ≤ v) :
    (X ◇ t.reg) ◇ (Supply.Tray.ramp h).reg ⇝ X ◇ v.reg :=
  assocG ⨟ idG ⨷ (Supply.Tray.ramp h).gate

def thru (h : t ≤ v) (x : Hall F.C (X ◇ t.reg)) : Hall F.C (X ◇ v.reg) :=
  run (forPad h) (x ⊠ hallO F.C _)

def thruB (h : t ≤ v) (x : Hall F.C (A ◇ X ◇ t.reg)) :
    Hall F.C (A ◇ X ◇ v.reg) :=
  run (idG ⨷ forPad h) (run assocG (x ⊠ hallO F.C _))

abbrev path (s : c.Stock) (X : Safe F.C.mood) :=
  (Whole.shelf F.C c.l).flight s.I X

lemma hop (h : t ≤ v) (x : Hall F.C (X ◇ t.reg)) :
    (s.path X).hop h x = thru h x := by
  change Supply.Tray.pad _ h _ = _
  rw [(Supply.Tray.ramp h).pad_eq, Whole.raw_fill]
  rfl

lemma place_thru (h : t ≤ v) (x : Hall F.C (X ◇ t.reg)) :
    s.place v (thru h x) = s.place t x := by
  rw [← hop]
  exact Whole.place_pad ..

lemma thruB_run (h : t ≤ v) (x : Hall F.C ((A ◇ X) ◇ t.reg)) :
    thruB h (run assocG x) = run assocG (thru h x) := by
  unfold thruB thru forPad
  circuit

lemma bends_run (x : Hall F.C ((A ◇ X) ◇ t.reg)) :
    s.bends t (run assocG x) = s.place t x := by
  rw [bends, run_inv]

lemma bends_thru (h : t ≤ v) (x : Hall F.C (A ◇ X ◇ t.reg)) :
    s.bends v (thruB h x) = s.bends t x := by
  rw [← run_inv' assocG x]
  rw [thruB_run,bends_run,bends_run, place_thru]

lemma iso_bends (t : s.Tray) : Isometry (s.bends (A := A) (X := X) t) :=
  (Whole.iso_place _ _ _).comp (isometry_run _)

lemma bills_bends (t : s.Tray) : Bills (s.bends (A := A) (X := X) t) :=
  (Whole.bills_place ..).after (bills_run _)

lemma bends_o (t : s.Tray) (x : Hall F.C (A ◇ X)) :
    s.bends t (run assocG (x ⊠ hallO _ _)) = s.solo x := by
  rw [bends_run]
  exact Whole.place_pack_o ..

@[elab_as_elim]
lemma induction {p : s.P (A ◇ X) → Prop} (cl : IsClosed {x | p x})
    (h : ∀ t x, p (s.bends t x)) (x) : p x :=
  Whole.induction F.C c.l cl (fun t x => show p (s.place t x) from
    s.bends_run x ▸ h t _) x

@[elab_as_elim]
lemma induction₂ {p : s.P (A ◇ X) → s.P (B ◇ Y) → Prop}
    (cl : IsClosed {z : _ × _ | p z.1 z.2})
    (h : ∀ t x y, p (s.bends t x) (s.bends t y)) (x y) : p x y :=
  Whole.induction₂ F.C c.l cl (fun t x y => show p (s.place t x) (s.place t y) from
    s.bends_run x ▸ s.bends_run y ▸ h t _ _) x y

abbrev Couple.tray (h : Couple s r u) (t : s.Tray) (v : r.Tray) : u.Tray :=
  (table F.C c.l).together h.h t v

lemma Couple.tensor_place (h : Couple s r u) (t : s.Tray) (v : r.Tray)
    (x : Hall F.C (X ◇ t.reg)) (y : Hall F.C (Y ◇ v.reg)) :
    h.tensor (s.place t x) (r.place v y) =
      u.place (h.tray t v) (run weaveG (x ⊠ y)) :=
  Whole.tensor_place ..

lemma Couple.attach_bends (h : Couple s r u) (t : s.Tray) (v : r.Tray)
    (x : Hall F.C (A ◇ X ◇ t.reg)) (y : Hall F.C (Y ◇ v.reg)) :
    h.attach (s.bends t x) (r.place v y) =
      u.bends (h.tray t v) (run (idG ⨷ weaveG) (run assocG (x ⊠ y))) := by
  rw [attach, bends, tensor_place, place, Whole.gate_place, bends, place]
  congr 1
  unfold weaveG wakeG
  circuit

lemma copies_place (A : Safe F.C.mood) (t : s.Tray) (x : Hall F.C (X ◇ t.reg)) :
    s.copies A (s.place t x) = s.bends t (hallO _ _ ⊠ x) := by
  rw [copies, bends, place, place, Whole.place, Whole.place, Stock.adjoin_put,
    Stock.gate_put, AuxiliaryCompletion.put_run, AuxiliaryCompletion.put_pack, AuxiliaryCompletion.put_hallO]
  congr 1
  circuit

lemma copies_solo (A : Safe F.C.mood) (x : Hall F.C X) :
    s.copies A (s.solo x) = s.solo (hallO _ _ ⊠ x) := by
  rw [copies, solo, solo, Whole.solo, Whole.solo, Stock.adjoin_base, Stock.gate_base,
    AuxiliaryCompletion.put_pack, AuxiliaryCompletion.put_hallO, run_swap]

lemma iso_copies (A : Safe F.C.mood) : Isometry (s.copies (X := X) A) :=
  ((table F.C c.l).gate_iso _).comp ((table F.C c.l).adjoin_iso _)

@[fun_prop]
lemma continuous_copies (A : Safe F.C.mood) : Continuous (s.copies (X := X) A) :=
  (iso_copies A).continuous

lemma Couple.iso_attach_left (h : Couple s r u) (x : s.P (A ◇ X)) :
    Isometry (h.attach (Y := Y) x) :=
  ((table F.C c.l).gate_iso _).comp ((table F.C c.l).iso_tensor_left _ _)

lemma Couple.iso_attach_right (h : Couple s r u) (y : r.P Y) :
    Isometry (fun x : s.P (A ◇ X) => h.attach x y) :=
  ((table F.C c.l).gate_iso _).comp ((table F.C c.l).iso_tensor_right _ _)

lemma Couple.copies_tensor (h : Couple s r u) (A : Safe F.C.mood)
    (x : s.P X) (y : r.P Y) :
    u.copies A (h.tensor x y) = h.attach (s.copies A x) y := by
  refine Whole.induction F.C c.l (isClosed_eq
    ((continuous_copies _).comp ((table ..).iso_tensor_right _ _).continuous)
    ((h.iso_attach_right _).continuous.comp (continuous_copies _))) ?_ x
  intro t z
  refine Whole.induction F.C c.l (isClosed_eq
    ((continuous_copies _).comp ((table ..).iso_tensor_left _ _).continuous)
    (h.iso_attach_left _).continuous) ?_ y
  intro v w
  change u.copies A (h.tensor (s.place _ _) (r.place _ _)) =
    h.attach (s.copies A (s.place _ _)) (r.place _ _)
  rw [tensor_place, copies_place, copies_place, attach_bends,
    run_assoc, run_par, run_id]

variable {T : Set s.Tray}

lemma span_copies (A : Safe F.C.mood) :
    Set.MapsTo (s.copies A) (span T X) (span T (A ◇ X)) :=
  Set.MapsTo.closure (by
    rintro _ ⟨t,ht,x,rfl⟩
    exact ⟨t,ht,_,(copies_place A t x).symm⟩) (continuous_copies A)

lemma span_univ : span (s := s) Set.univ X = Set.univ :=
  Set.eq_univ_of_forall (Whole.induction F.C c.l isClosed_closure
    (fun t x => subset_closure ⟨t,trivial,x,rfl⟩))

lemma span_bends {t : s.Tray} (ht : t ∈ T) (x : Hall F.C (A ◇ X ◇ t.reg)) :
    s.bends t x ∈ span T (A ◇ X) :=
  subset_closure ⟨t,ht,_,rfl⟩

end Pitch.Stock

open scoped NNReal
open Pitch.Stock

/-- Maps commuting with amplification at the tail. -/
structure BentMap (F : Pod ι) (A B : Safe F.C.mood) where
  fn {X} : Hall F.C (A ◇ X) → Hall F.C (B ◇ X)
  rate : ℝ≥0
  lip {X} : LipschitzWith rate (fn (X := X))
  pair {X Y} (x : Hall F.C (A ◇ X)) (y : Hall F.C Y) :
    fn (run assocG (x ⊠ y)) = run assocG (fn x ⊠ y)
  tail {X Y} (x : Hall F.C (A ◇ X)) (g : X ⇝ Y) :
    fn (run (idG ⨷ g) x) = run (idG ⨷ g) (fn x)

namespace BentMap
variable {c : Pitch F} {s r u : c.Stock} {A B X Y : Safe F.C.mood}
variable (f : BentMap F A B)

def stage (t : s.Tray) (x : Hall F.C ((A ◇ X) ◇ t.reg)) : s.P (B ◇ X) :=
  s.bends t (f.fn (run assocG x))

def act : s.P (A ◇ X) → s.P (B ◇ X) :=
  (Whole.port F.C c.l s.I _).lift f.stage

lemma compat : (s.path (A ◇ X)).Compat f.stage := by
  intro t v h x
  rw [stage, hop, ← thruB_run, thruB, f.tail, f.pair]
  exact bends_thru ..

lemma rate_stage (t : s.Tray) : LipschitzWith f.rate (f.stage (X := X) t) := by
  simpa only [one_mul, mul_one] using! (iso_bends t).lipschitzWith.comp
    ((f.lip (X := X ◇ t.reg)).comp (isometry_run assocG).lipschitzWith)

lemma continuous : Continuous (f.act (s := s) (X := X)) :=
  ((Whole.port F.C c.l s.I _).lipschitz_lift f.compat f.rate_stage).continuous

lemma act_bends (t : s.Tray) (x : Hall F.C (A ◇ X ◇ t.reg)) :
    f.act (s.bends t x) = s.bends t (f.fn x) := by
  refine ((Whole.port F.C c.l s.I _).lift_land f.compat f.rate_stage t _).trans ?_
  rw [stage, run_inv']

lemma act_solo (x : Hall F.C (A ◇ X)) :
    f.act (s.solo x) = s.solo (f.fn x) := by
  rw [← bends_o .nil, act_bends, f.pair, bends_o]

lemma act_span (T : Set s.Tray) :
    Set.MapsTo f.act (span T (A ◇ X)) (span T (B ◇ X)) :=
  Set.MapsTo.closure (by
    rintro _ ⟨t,ht,x,rfl⟩
    rw [← bends_run, act_bends]
    exact ⟨t,ht,_,rfl⟩) f.continuous

lemma act_attach (h : Couple s r u) (x : s.P (A ◇ X)) (y : r.P Y) :
    f.act (h.attach x y) = h.attach (f.act x) y := by
  refine Pitch.Stock.induction
    (isClosed_eq (f.continuous.comp (h.iso_attach_right y).continuous)
      ((h.iso_attach_right y).continuous.comp f.continuous)) ?_ x
  intro t z
  refine Whole.induction F.C c.l
    (isClosed_eq (f.continuous.comp (h.iso_attach_left _).continuous)
      (h.iso_attach_left _).continuous) ?_ y
  intro v d
  change f.act (h.attach _ (r.place v d)) = h.attach _ (r.place v d)
  rw [act_bends, h.attach_bends, h.attach_bends, act_bends, f.tail, f.pair]

end BentMap
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
