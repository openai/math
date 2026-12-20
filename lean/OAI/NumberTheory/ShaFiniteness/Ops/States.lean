module

public import OAI.NumberTheory.ShaFiniteness.Ops.Model
public import OAI.NumberTheory.ShaFiniteness.FS.Core
public import OAI.NumberTheory.ShaFiniteness.Tape.Cuts

/-!
# The state lattice

It is exactly the rank closure of nice cuts. Its cuts are good (in
particular admissible), spectator-invariant, and embed in every slot.
Cheap cuts in the state lattice form a complete sublattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} [TapeTheory]

namespace FS

variable (S : FS D)

@[simp] lemma nice_top : S.Nice ⊤ := ⟨⟨S.good_top, S.tape.small_top⟩, S.tape.sp_top⟩
@[simp] lemma nice_bot : S.Nice ⊥ := ⟨⟨S.good_bot, S.tape.small_bot⟩, S.tape.sp_bot⟩

namespace Nice
variable {S} {X Y : S.tape.Cut}

lemma inf (h : S.Nice X) (k : S.Nice Y) : S.Nice (X ⊓ Y) :=
  ⟨⟨h.good.inf k.good, h.small.inf k.small⟩, h.inv.inf k.inv⟩

lemma sup (h : S.Nice X) (k : S.Nice Y) : S.Nice (X ⊔ Y) :=
  ⟨⟨h.good.sup k.good, h.small.sup k.small⟩, h.inv.sup k.inv⟩

lemma motion (h : S.Nice X) (g) : S.Nice (S.tape.motion g X) :=
  ⟨⟨h.good.map (Op.rat_gate g), h.small.motion g⟩, h.inv.motion g⟩

end Nice

lemma basis_nice : IsBasisLattice {X | S.Nice X} where
  supClosed _ h _ k := Nice.sup h k
  infClosed _ h _ k := Nice.inf h k
  top_mem := S.nice_top
  bot_mem := S.nice_bot

lemma mem_states {X} : X ∈ S.states ↔ X ∈ closure {X | S.Nice X} := by
  constructor
  · intro h
    refine S.states_le (L := S.basis_nice.complete)
      (fun _ h => S.basis_nice.subset_complete h) (fun g Y k => ?_) h
    exact Set.MapsTo.closure (fun _ h => Nice.motion h g)
      (S.tape.motion g).toPush.continuous k
  · exact fun h => closure_minimal (fun _ h => Nice.mem_states h) S.states.isClosed h

lemma good (X : S.states) : S.Good X :=
  closure_minimal (fun _ (h : S.Nice _) => h.good) S.closed_good
    ((S.mem_states).mp X.property)

lemma inv (X : S.states) : S.tape.Sp X :=
  closure_minimal (fun _ (h : S.Nice _) => h.inv) S.tape.isClosed_sp
    ((S.mem_states).mp X.property)

lemma adm (X : S.states) : S.tape.Adm X := (S.good X).adm

lemma nice_iff (X : S.states) : S.Nice X ↔ S.tape.Small X :=
  ⟨fun h => h.small, fun h => ⟨⟨S.good X, h⟩, S.inv X⟩⟩

/-- Nice cuts within the state lattice. -/
def fin : Set S.states := {X | S.Nice X}

lemma basis_fin : IsBasisLattice S.fin := S.basis_nice.restrict S.states

lemma dense_fin : Dense S.fin :=
  Subtype.dense_iff.mpr (by
    intro _ hx
    refine closure_mono ?_ (S.mem_states.mp hx)
    exact fun X (h : S.Nice X) => ⟨⟨X, h.mem_states⟩, h, rfl⟩)

lemma embed_realize (s : S.menu) : Embed s.val.width (S.realize s) where
  nonneg := s.val.width_pos.le
  top := S.view_top s
  mono X Y := (S.tie.view_le_view s (S.good X) (S.good Y)).mpr
  len_eq X := S.tie.len_view s (S.good X)
  inf X Y := S.tie.view_inf s (S.good X) (S.good Y)

lemma realize_motion (s : S.menu) (g) (X : S.states) :
    S.realize s (S.motion g X) = ((S.slot s).vert (Op.gate g)).map (S.realize s X) :=
  S.tie.view_map s (S.good X) (Op.rat_gate g)

@[simp] lemma cheap_bot : S.Cheap ⊥ := S.tape.cheap_bot
@[simp] lemma cheap_top : S.Cheap ⊤ := S.tape.cheap_top

namespace Cheap
variable {S} {X Y : S.states}

lemma raw (h : S.Cheap X) : S.tape.Cheap X := h

lemma nice (h : S.Cheap X) : S.Nice X := (S.nice_iff X).mpr h.raw.small

lemma inf (h : S.Cheap X) (k : S.Cheap Y) : S.Cheap (X ⊓ Y) :=
  h.raw.inf k

lemma sup (h : S.Cheap X) (k : S.Cheap Y) : S.Cheap (X ⊔ Y) :=
  h.raw.sup k

lemma motion (h : S.Cheap X) (g) : S.Cheap (S.motion g X) :=
  h.raw.motion g

end Cheap

lemma basis_cheap : IsBasisLattice {X | S.Cheap X} :=
  S.tape.basis_cheap.restrict _

lemma isClosed_cheap : IsClosed {X | S.Cheap X} :=
  S.tape.isClosed_cheap.preimage continuous_subtype_val

def cheapLattice : CompleteSublattice S.states :=
  .ofClosed {X | S.Cheap X} S.cheap_bot S.cheap_top S.basis_cheap.sup_mem
    S.basis_cheap.inf_mem S.isClosed_cheap

lemma mem_cheapLattice {X} : X ∈ S.cheapLattice ↔ S.Cheap X := Iff.rfl

variable [FlagTheory.{1}] (x y : S.State)

lemma rate_raw : rate (F S.tape.Cut) = 1 := (rate_F _).trans S.tape.total_cut

lemma isometry_rawFlag : Isometry S.rawFlag := S.states.embed.isometry_push

lemma len_rawFlag : len (S.rawFlag x) = len x :=
  (S.states.embed.toGrade.len_push x).trans (one_mul _)

lemma pair_rawFlag : pair (S.rawFlag x) (S.rawFlag y) = pair x y :=
  (S.states.embed.pair_push x y).trans (one_mul _)

lemma rawFlag_le_rawFlag : S.rawFlag x ≤ S.rawFlag y ↔ x ≤ y := by
  simp only [le_iff_cut, cut_rawFlag]
  rfl

lemma rawFlag_indic (X : S.states) : S.rawFlag (indic X) = indic (X : S.tape.Cut) :=
  S.states.embed.toPush.push_ind _

lemma rawFlag_zero : S.rawFlag 0 = 0 := S.states.embed.toPush.push_zero

lemma rawFlag_shift (a) : S.rawFlag (shift x a) = shift (S.rawFlag x) a :=
  S.states.embed.toPush.push_shift ..

lemma rawFlag_act (k : Gate) : S.rawFlag (gateAct S.motion k x) =
    gateAct S.tape.motion k (S.rawFlag x) :=
  S.states.embed.toPush.push_gateAct (S.coe_motion k) x

end FS

namespace Model

variable [FlagTheory.{1}] (S : Model D)

lemma cheap_action {X} (h : S.Cheap X) (g) : S.Cheap (S.meter.action g X) := by
  rw [S.action]
  exact h.motion g

lemma cheap_eval (z t) : S.Cheap (cut (S.meter.eval z) t) := by
  rw [Meter.eval, Meter.act, gateAct, (S.meter.action _).toPush.cut_push]
  exact S.cheap_action (S.cheap_dial ..) _

lemma cheap_read {α : Type*} (r : TapeBits → α) (t) :
    S.Cheap (cut (S.meter.read r) t) :=
  S.cheap_eval ..

end Model
end OAI.NumberTheory.ShaFiniteness
