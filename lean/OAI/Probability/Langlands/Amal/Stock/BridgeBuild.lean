module

public import OAI.Probability.Langlands.Amal.Stock.Joint
public import OAI.NumberTheory.Langlands.RankAPI
public import OAI.NumberTheory.Langlands.CouplingAttainment
import OAI.Probability.Langlands.Amal.Coupling
import OAI.Probability.Langlands.Amal.Stock.Stage
import OAI.Probability.Langlands.Amal.Independence
import OAI.CategoryTheory.Langlands.BatteryPack
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Constructing the bridge
-/



noncomputable section

namespace OAI.Probability.Langlands.Amal

open scoped NumberTheory.Langlands.Ac
namespace Stock

open CategoryTheory.Langlands NumberTheory.Langlands

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "K" => Cube S A


variable {W : World A} (s : Stock Λ W)
variable {E : Set (Cube (Slots Λ ℕ) A)} (w : Witness E)

open Ctx

theorem witness (h : BatterySequences A) {p} (g : Probe E p) : Nonempty (Witness E) := by
  let x : Shot → A := fun i => (p i.2).obj
  obtain ⟨D,l,⟨r⟩⟩ := BatteryPack.exists_pack x (fun _ => Test.len_one _) h
  have u i : Function.Injective (leaf (α := Shot) i).lab := fun _ _ _ => rfl
  refine ⟨p,g,D,l,fun i => r.get _ (u i),?_⟩
  intro i j ne a b
  have t : Function.Injective ((leaf i).pair (leaf j)).lab := by
    rintro (_|_) (_|_) k
    · rfl
    · exact (ne k).elim
    · exact (ne k.symm).elim
    · rfl
  rw [r.get_extend (.inl ..) _ t,r.get_extend (.inr ..) _ t,send_trans,send_trans,
    Emb.port_inl,Emb.port_inr,send_inl,send_inr,← send_seq,← send_seq,wr_seq_wl,wl_seq_wr]

abbrev mates (D : A) :=
  Coupling (s.row.evalAF (.id A)) (s.pin.evalAF W.j) (obj Rtr D)

variable {s w} {D : A}

theorem mates_ext (r : s.mates D) (f : Mor D D) :
    r.rel (s.row.obj ◁ₐ f) (s.pin.obj ◁ₐ W.j.map f) := by
  have h : r.rel (s.row.eval (.id A) (atom 1 f)) (s.pin.eval W.j (atom 1 f)) := r.maps _
  rw [Env.eval_atom,Env.eval_atom,Env.one,Env.one] at h
  exact h

theorem mates_proj (z : s.Points w) (r : s.mates D) {P : A} (e : IsoA D (s.post w ⊗ₒ P)) :
    r.rel (Bridge.atSplit z.p e) (Bridge.atSplit z.q (splitIso W.j e)) := by
  let f := fun m => s.bolt w (0,m)
  refine r.aim (l := late) (fun m => relay (.mk P e.symm) (f m))
    (fun _ _ => by unfold f; rw [← relay_seq,← relay_seq,s.bolt_comm]) ?_ ?_
  · have h := Aim.relay_map s.row (.id A) e f (z.ha 0)
    rw [splitIso_id] at h
    exact h
  · exact Aim.relay_map s.pin W.j e f (z.hb 0)

theorem comm (z : s.Points w) {v : Ctx Bool} (e f : Bridge.edge.Emb v) :
    Bridge.place z.p e ≫ₐ Bridge.place z.p f =
      Bridge.place z.p f ≫ₐ Bridge.place z.p e := by
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat v.pos
  obtain ⟨r⟩ := s.stage w (v := v) i (fun _ _ h => hi (Prod.mk.inj h).2)
  exact r.commute z e f

variable (s) [LengthComplete A] [LengthComplete W.B] [RankGenerationAPI]

public theorem build_bridge (ν : Spectrum s.paper) (h : BatterySequences A)
    {p} (g : Probe E p) :
    Nonempty (Bridge W.j (fun l => ν.μ.real (eventAt E l))) := by
  obtain ⟨w⟩ := witness h g
  obtain ⟨z⟩ := s.points w ν
  have mates (X : A) : Nonempty (s.mates X) := by
    apply Coupling.exists_of
    rintro ⟨_⟩ ⟨_⟩ a; exact s.replica a
  let r := fun X => (mates X).some
  exact ⟨{
    row := s.row.obj
    col := s.post w
    pin := s.pin.obj
    row_len := s.iid.base
    col_len := s.post_norm w
    pin_len := s.pin_mass
    p := z.p
    idempotent := (z.ha 0).idem
    commute := comm z
    law i hi := (s.stage w i hi).some.law z ν
    q := z.q
    independent := z.independent
    rel X := (r X).rel
    rel_sub := (r _).sub
    rel_seq := (r _).seq
    rel_rk := (r _).rk
    rel_closed X := (r X).closed
    rel_ext := mates_ext (r _)
    rel_proj := mates_proj z (r _) }⟩

end Stock
end OAI.Probability.Langlands.Amal
