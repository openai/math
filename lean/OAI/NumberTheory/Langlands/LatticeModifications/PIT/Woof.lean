module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer

/-!
# Rereading rows of a flattened yearbook

A row is just literal year restrictions with a separate ultrafilter.
We will always reread station rows with `trim := RoleSpare`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I J : Type} {U : UFrame I} {B : I → Type}

structure Woof (J : Type) (U : UFrame I) (B : I → Type) where
  inner (i) : UFrame (B i)
  toYear (i) : B i → J

namespace Woof

variable (w : Woof J U B)

structure Holds (flat : UFrame J) : Prop where
  iff {P : J → Prop} :
    (∀ᶠ j in flat.f, P j) ↔ ∀ᶠ i in U.f, ∀ᶠ b in (w.inner i).f, P (w.toYear i b)

@[instance_reducible]
def station (s : Station J) (i) : Station (B i) where
  U := w.inner i
  K := fun b => s.K (w.toYear i b)
  s := fun b => s.s (w.toYear i b)
  F := s.F
  pad := s.pad
  batch := s.batch
  trim := RoleSpare (w.inner i)
  starts := fun b => s.starts (w.toYear i b)

@[instance_reducible]
def machine (M : Machine J) (i) : Machine (B i) where
  bench b := M.bench (w.toYear i b)
  R b := M.R (w.toYear i b)
  Mask b := M.Mask (w.toYear i b)

variable {D ι : Type} {M : Machine J}

@[instance_reducible]
def lamp (p : Lamps M) (i) : Lamps (w.machine M i) :=
  fun b => p (w.toYear i b)

variable {p : Lamps M}

@[instance_reducible]
def plate (P : Plate p) (i) : Plate (w.lamp p i) :=
  fun b => P (w.toYear i b)

@[instance_reducible]
def duplex (d : Duplex p D) (i) : Duplex (w.lamp p i) D where
  zone := d.zone
  cut a c := w.plate (d.cut a c) i

abbrev read {α : Type} (x : J → α) (i) : B i → α :=
  fun b => x (w.toYear i b)

@[instance_reducible]
def entry (e : Entry J D) (i) : Entry (B i) D where
  width := e.width
  year := w.read e.year i
  yaw := e.yaw

@[instance_reducible]
def ray [AddCommGroup D] (θ : ℚ →+ Entry J D) (i) : ℚ →+ Entry (B i) D where
  toFun t := w.entry (θ t) i
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

variable {n : ℕ}

abbrev words (Y : Fin n → J → Tokens) (i) : Fin n → B i → Tokens :=
  fun a => w.read (Y a) i

@[instance_reducible]
def battery (E : Battery M) (i) : Battery (w.machine M i) :=
  fun b => E (w.toYear i b)

variable {E : Battery M} {Y : Fin n → J → Tokens}

@[instance_reducible]
def steps (f : ∀ a, StepOp (Y a) E) (i) :
    ∀ a, StepOp (w.words Y i a) (w.battery E i) :=
  fun a b => (f a).val (w.toYear i b)

namespace Holds

variable {w} {flat : UFrame J}

/-- Convergence follows from row convergence. -/
lemma tendsto (h : w.Holds flat) {α : Type} {z : Filter α} {x : J → α}
    (g : ∀ᶠ i in U.f, Tendsto (w.read x i) (w.inner i).f z) :
    Tendsto x flat.f z :=
  tendsto_def.2 fun _ hS => h.iff.mpr (g.mono fun _ hi => hi hS)

variable {A : J → Tokens}

lemma buffered (h : w.Holds flat) {p}
    (g : Buffered flat p A) :
    ∀ᶠ i in U.f, Buffered (w.inner i) p (w.read A i) := by
  obtain ⟨r, hr, g⟩ := g
  exact (h.iff.mp g).mono fun _ hi => ⟨r,hr,hi⟩

lemma spare (h : w.Holds flat) (g : Spare flat A) :
    ∀ᶠ i in U.f, Spare (w.inner i) (w.read A i) := by
  filter_upwards [h.buffered g.batchSpare, h.buffered g.roleSpare] with i hi hi'
  exact ⟨hi,hi'⟩

lemma allowed (h : w.Holds flat) {K F} (g : Allowed flat K F A) :
    ∀ᶠ i in U.f, Allowed (w.inner i) (w.read K i) F (w.read A i) := by
  filter_upwards [h.iff.mp g.valid, h.iff.mp g.fits] with i hi hi'
  exact ⟨hi,hi'⟩

lemma usage (h : w.Holds flat) {K F r} (g : Usage flat K F r A) :
    ∀ᶠ i in U.f, Usage (w.inner i) (w.read K i) F (w.read r i) (w.read A i) := by
  filter_upwards [h.allowed g.toAllowed, h.spare g.spare, h.iff.mp g.regular, h.iff.mp g.roles]
  exact fun _ a b c d => ⟨a,c,d,b⟩

variable {s : Station J}

lemma fits (h : w.Holds s.U) {m C} (g : Fits s A m C) :
    ∀ᶠ i in U.f, Fits (w.station s i) (w.read A i) (w.read m i) (w.read C i) := by
  filter_upwards [h.iff.mp g.disj, h.iff.mp g.before] with i hi hi'
  exact ⟨hi,hi'⟩

lemma isOpen (h : w.Holds s.U) (g : s.Open A) :
    ∀ᶠ i in U.f, (w.station s i).Open (w.read A i) := by
  filter_upwards [h.buffered g.spare, h.iff.mp g.regular] with i hi hi'
  exact ⟨hi,hi'⟩

lemma quiet (h : w.Holds s.U) :
    Quiet s Y ↔ ∀ᶠ i in U.f, Quiet (w.station s i) (w.words Y i) := by
  refine ⟨fun g => eventually_all.2 (fun a => h.iff.mp (g a)), fun g a => ?_⟩
  exact h.iff.mpr (g.mono fun _ hi => hi a)

lemma setup (h : w.Holds s.U) {e : Entry J D}
    (fixed : ∀ᶠ j in s.U.f, e.year j = e.width)
    (g : Schedule.SetUp s e Y E) :
    ∀ᶠ i in U.f, Schedule.SetUp (w.station s i) (w.entry e i) (w.words Y i) (w.battery E i) := by
  filter_upwards [h.iff.mp fixed, h.iff.mp g.approaches.current, h.iff.mp g.approaches.le,
    h.iff.mp g.disj, eventually_all.2 fun a => h.iff.mp (g.pay a),
    h.iff.mp g.rank, h.usage g.usage] with i hi c l d pay rank u
  exact ⟨g.nonneg,⟨g.approaches.supports,c,l,
    tendsto_const_nhds.congr' (hi.mono fun _ hb => hb.symm)⟩,d,pay,rank,u⟩

end Holds

variable [AddCommGroup D] (s : Station J) (θ : ℚ →+ Entry J D)
variable (d : Duplex p D) (h : Heading D ι)
variable (rowD : ∀ i, Duplex (w.lamp p i) D) (rowH : I → Heading D ι)

/-- Paying on retaken plain columns (possibly for a different
duplex in each row) suffices for paying the original fee. -/
def Relays : Prop :=
  ∀ t, 0 < t → ∀ {n : ℕ} {Y : Fin n → J → Tokens} {E : Battery M}
    (f : ∀ a, StepOp (Y a) E),
    Schedule.SetUp s (θ t) Y E →
    Quiet s Y →
    (∀ᶠ i in U.f,
      let s' := w.station s i
      Schedule.SetUp s' (w.ray θ i t) (w.words Y i) (w.battery E i) ∧
      Quiet s' (w.words Y i) ∧
      RunsFee s' s'.Open (rowD i) (rowH i) (θ t).width (θ t).yaw
        (fun a => Op.ofStep (w.steps f i a))) →
    RunsFee s s.Open d h (θ t).width (θ t).yaw (fun a => Op.ofStep (f a))

/-- Row ceilings can be collected into a yearly schedule. -/
def Collects : Prop :=
  ∀ m : ∀ i, B i → ℕ, ∃ y, ∀ᶠ i in U.f, w.read y i =ᶠ[(w.inner i).f] m i

lemma collects_of_inverse (f : J → Σ i, B i)
    (h : ∀ᶠ i in U.f, ∀ᶠ b in (w.inner i).f, f (w.toYear i b) = ⟨i,b⟩) :
    w.Collects := by
  intro m
  refine ⟨fun j => m (f j).1 (f j).2, h.mono fun i hi => hi.mono fun b e => ?_⟩
  exact congrArg (fun z => m z.1 z.2) e

@[instance_reducible]
def sigma (U : UFrame I) (V : ∀ i, UFrame (B i)) : Woof (Σ i, B i) U B :=
  ⟨V, fun i b => ⟨i,b⟩⟩

lemma sigma_collects (V : ∀ i, UFrame (B i)) : (sigma U V).Collects :=
  collects_of_inverse _ id (.of_forall fun _ => .of_forall fun _ => rfl)

lemma sigma_holds (V : ∀ i, UFrame (B i)) : (sigma U V).Holds (U.bind V) :=
  ⟨by intro; exact U.eventually_bind⟩

end Woof
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
