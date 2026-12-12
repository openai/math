module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FlagPlans

/-!
# Reading the field apartment

For *Arithmetic estimates* B6, *p-adic Schanuel* §7.3. Syntax for varying pairs of bases
and the product in an adaptation, on the register
of lists (expressed back in original coordinates).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation
open Filter

variable {ι : Type} {m : ValuedScale ι} {n : ℕ}
variable (K : ι → Type) [∀ i, Field (K i)] (n) in
structure FieldFlagPair where
  B : ∀ i, Forms (K i) n
  T : ∀ i, Forms (K i) n

namespace FieldFlagPair

variable {K : ι → Type} [∀ i, Field (K i)]

/-- A choice of adapted coordinates. -/
structure Script (c : FieldFlagPair n K) (p : Course m n) where
  E : ∀ i, Forms (K i) n
  pos : ι → Pos n
  adapt : ∀ i, Forms.Adapt (c.B i) (c.T i) (p.seq i) (E i) (pos i)

def Same (c d : FieldFlagPair n K) (p q : Course m n) : Prop :=
  ∀ᶠ i in m.U,
    Forms.bot (c.B i) (p.seq i).1 = Forms.bot (d.B i) (q.seq i).1 ∧
    Forms.top (c.T i) (p.seq i).2 = Forms.top (d.T i) (q.seq i).2

lemma exists_flagScript (F : FlagTemplates) (c : FieldFlagPair n K) (p : Course m n) :
    Nonempty (c.Script p) := by
  choose E q h using fun i => F.both (c.B i) (c.T i) (p.seq i)
  exact ⟨E,q,h⟩

variable (X : Safe m) [g : ∀ i, AddCommGroup (X i)] [∀ i, Module (K i) (X i)]

/-- The whole apartment. -/
@[implicit_reducible]
def deck (F : FlagTemplates) (c : FieldFlagPair n K) : Deck X (axes X n) n :=
  ⟨g, inferInstance, fun i => Forms.chart (X i) (c.B i) (c.T i),
    fun _ => F.clear _ _ _⟩

variable {c : FieldFlagPair n K} {p : Course m n}

/-- The choice yields a pick with the literal coordinates and temperatures. -/
lemma Script.legible (F : FlagTemplates) (s : c.Script p) :
    ∃ x : (c.deck X F).Pick p, (p.pos x.plan).seq = s.pos ∧
      ∀ i, x.axis i = ((s.E i).readout (X := X i)).symm.toEquiv := by
  choose w hw h e using fun i => F.fit (X i) _ _ _ _ _ (s.adapt i)
  exact ⟨⟨w, hw⟩,funext e,fun i => congrArg (fun r => r.symm.toEquiv) (h i)⟩

end FieldFlagPair

/-- Lattice depends only on the two filtrations, even for paired
prices not in FlagTemplateLaws. Equality may even refer to the filtrations
with temperatures replaced by limits. -/
def FieldFlagsAgree [OperatorBounds] (s : Screen m) : Prop :=
  ∀ (F : FlagTemplates)
    {n : ℕ} {X : Safe m} {K : ι → Type} [∀ i, Field (K i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module (K i) (X i)]
    (_ : X.Warm)
    {c d : FieldFlagPair n K} {p q : Course m n}
    (x : (c.deck X F).Pick p) (y : (d.deck X F).Pick q),
      c.Same d p q ∨ c.Same d (.fixed (m := m) p.lim) (.fixed q.lim) →
      s.display x.track = s.display y.track

variable [OperatorBounds] (C : PriceSystem ι) (X : Safe C.mood)

/-- Hall-valued product in a system of axes. -/
def axisProduct : {n : ℕ} → (Fin n → Hall C X) → Hall C (axes X n)
  | 0, _ => hallO ..
  | 1, f => run (AdmissibleGate.perm fun _ => (only_axis _).symm) (f 0)
  | _+2, f => run (AdmissibleGate.perm fun _ => (split_axis _).symm)
      (f 0 ⊠ axisProduct (Fin.tail f))

lemma ennead_empty (f : Fin 0 → Hall C X) :
    axisProduct C X f = hallO .. := by rw [axisProduct]

lemma ennead_one (f : Fin 1 → Hall C X) :
    axisProduct C X f = run (AdmissibleGate.perm fun _ => (only_axis _).symm) (f 0) := by rw [axisProduct]

lemma ennead_more (f : Fin (n+2) → Hall C X) :
    axisProduct C X f = run (AdmissibleGate.perm fun _ => (split_axis _).symm)
      (f 0 ⊠ axisProduct C X (Fin.tail f)) := by rw [axisProduct]

abbrev flags (g : ∀ i, AddCommGroup (X i)) (p : Course C.mood n) :=
  fun j => C.flag X g (p.b j).lim (p.t j).lim

structure FieldApartmentLaws : Prop where
  kiln : OperatorBounds
  eventual [OperatorBounds] {ι : Type} (C : PriceSystem ι) {X : Safe C.mood} {x y : Track X}
    (h : ∀ᶠ i in C.U, x.tile i = y.tile i) :
    x.lat C = y.lat C
  cold [OperatorBounds] {ι : Type} {m : ValuedScale ι} {b : ColdModel m} {v}
    (h : b.RealizesProfile v) : FieldFlagsAgree b.screen
  paired [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (h : Pairing C b v) :
    FieldFlagsAgree (Screen.live C)
  points [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} (h : Pairing C b v)
    (l : FlagTemplateLaws C) {n : ℕ} {X Y : Safe C.mood} (hX : X.Warm)
    {d : Deck X Y n} {p} (x : d.Pick p) :
    (Screen.live C).cell x.track =
      run (AdmissibleGate.perm x.axis) (axisProduct C X (flags C X d.g (p.pos x.plan)))

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
