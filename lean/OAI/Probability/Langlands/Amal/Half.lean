module

public import OAI.Probability.Langlands.Amal.Stock
public import OAI.NumberTheory.Langlands.CouplingAttainment
import OAI.CategoryTheory.Langlands.BatteryPack
public import OAI.Probability.Langlands.Amal.Tuple
import OAI.Probability.Langlands.Amal.Duet
import OAI.Probability.Langlands.Amal.Drum
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-!
# True rotor action, splitting in half
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

open Ctx Slots
variable {Λ : Type} {B : Ac.{0}} [Tensor B]

namespace Drum

structure Tower (x : Tuple Λ B) (P : B) where
  s : ℕ → Shape
  b (n) : (s n).pos ↪ ℕ
  covers (n) : Set.Iio n ⊆ Set.range (b n)
  port (n) : Port (castPow x (s n)) P
  step (n) : Emb (s n) (s (n+1))
  lab (n i) : b (n+1) (step n i) = b n i
  next (n) : port n = ((step n).port (castObj x)).trans (port (n+1))

namespace Tower

open Filter

variable {x : Tuple Λ B} {P : B} (t : Tower x P)

theorem enough (r : Rotor Λ) : ∀ᶠ n in atTop, Fits r (t.b n) := by
  obtain ⟨n,hn⟩ := r.exists_bound
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.mono ((Set.Iio_subset_Iio hm).trans (t.covers m))

theorem stab_le {r : Rotor Λ} {n} (h : Fits r (t.b n)) (m : ℕ) (hm : n ≤ m) :
    ∃ k : Fits r (t.b m),
      send (t.port n) (run x h) = send (t.port m) (run x k) := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨h,rfl⟩
  | succ m _ ih =>
    obtain ⟨k,e⟩ := ih
    have k' : Fits r (t.b (m+1)) := k.mono (by rintro _ ⟨i,rfl⟩; exact ⟨_,t.lab m i⟩)
    refine ⟨k', ?_⟩
    rw [e,t.next m,send_trans,extend x k k' _ (.refl _) (t.lab m) (Rotor.place_refl r)]

theorem stable (r : Rotor Λ) :
    ∃ a : Mor P P, ∀ n, ∀ h : Fits r (t.b n), a = send (t.port n) (run x h) := by
  obtain ⟨n,h⟩ := (t.enough r).exists
  refine ⟨send (t.port n) (run x h),fun m k => ?_⟩
  rcases le_total n m with e|e
  · exact (t.stab_le h m e).choose_spec
  · exact (t.stab_le k n e).choose_spec.symm

@[instance_reducible] def env : Env (Rotor Λ) B where
  obj := P
  act r := (t.stable r).choose
  one := by rw [(t.stable _).choose_spec 0 Rotor.one_on,run_one,send_aid]
  mul r r' := by
    obtain ⟨n,h,k⟩ := ((t.enough r).and (t.enough r')).exists
    rw [(t.stable _).choose_spec n (h.mul k),(t.stable _).choose_spec n h,
      (t.stable _).choose_spec n k,run_mul,send_seq]

theorem act_eq {r : Rotor Λ} {n} (h : Fits r (t.b n)) :
    t.env.act r = send (t.port n) (run x h) := (t.stable r).choose_spec n h

theorem port_zero : ∃ p : Port x.obj P,
    ∀ l, t.env.act (Rotor.tag 0 [l]) = send p (x.op l) := by
  obtain ⟨i,hi⟩ := t.covers 1 (Nat.zero_lt_one)
  let e : Emb solo (t.s 1) := ⟨fun _ => i,fun _ _ _ => rfl,fun _ => rfl⟩
  let b : solo.pos ↪ ℕ := ⟨fun _ => 0,fun _ _ _ => rfl⟩
  refine ⟨(e.port (castObj x)).trans (t.port 1),fun l => ?_⟩
  have h : Fits (Rotor.tag 0 [l]) b := by apply Rotor.tag_on; exact ⟨(),rfl⟩
  have k : Fits (Rotor.tag 0 [l]) (t.b 1) := by apply Rotor.tag_on; exact ⟨i,hi⟩
  have z : run x h = x.op l := (run_solo x b _).trans (Mor.seq_aid _)
  rw [act_eq _ k, send_trans, ← extend x h k e (.refl _) (fun _ => hi) (Rotor.place_refl _),z]

def mixed (n) : ((t.s n).pair (t.s n)).pos ↪ ℕ :=
  ⟨Sum.elim (fun i => evens (t.b n i)) (fun i => odds (t.b n i)),by
    have d (i j) : evens i ≠ odds j := by rw [evens_apply,odds_apply]; omega
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl ((t.b n).injective (evens.injective e))
    · exact (d _ _ e).elim
    · exact (d _ _ e.symm).elim
    · exact congrArg Sum.inr ((t.b n).injective (odds.injective e))⟩

@[instance_reducible] def double : Tower x (P ⊗ₒ P) where
  s n := pair (t.s n) (t.s n)
  b := t.mixed
  covers n := by
    intro k hk
    obtain ⟨i,h⟩ := t.covers n (show k/2 < n from lt_of_le_of_lt (Nat.div_le_self _ _) hk)
    rcases Nat.mod_two_eq_zero_or_one k with e|e
    · exact ⟨.inl i,show 2 * t.b n i = k by omega⟩
    · exact ⟨.inr i,show 2 * t.b n i+1 = k by omega⟩
  port n := duet (t.port n) (t.port n)
  step n := (t.step n).pair (t.step n)
  lab n := by
    rintro (i|i)
    · exact congrArg evens (t.lab ..)
    · exact congrArg odds (t.lab ..)
  next n := by rw [t.next n,duet_pre]

theorem even (r) : t.double.env.act (Rotor.place evens r) = t.env.act r ▷ₐ P := by
  obtain ⟨n,h,k⟩ := ((t.enough r).and (t.double.enough (Rotor.place evens r))).exists
  change Fits _ (t.mixed n) at k
  rw [t.double.act_eq k,t.act_eq h,← extend x h k (.inl ..) evens (fun _ => rfl) rfl,
    Emb.port_inl,send_inl]
  change send (duet _ _) _ = _
  rw [duet_send,send_aid]

theorem odd (r) : t.double.env.act (Rotor.place odds r) = P ◁ₐ t.env.act r := by
  obtain ⟨n,h,k⟩ := ((t.enough r).and (t.double.enough (Rotor.place odds r))).exists
  change Fits _ (t.mixed n) at k
  rw [t.double.act_eq k,t.act_eq h,← extend x h k (.inr ..) odds (fun _ => rfl) rfl,
    Emb.port_inr,send_inr]
  change send (duet _ _) _ = _
  rw [duet_send,send_aid]

abbrev row : ℕ → Ctx ℕ
  | 0 => .one
  | n+1 => (row n).pair (.leaf n)

theorem row_range (n : ℕ) (i) : i ∈ Set.range (row n).lab ↔ i < n := by
  induction n with
  | zero => exact ⟨fun ⟨k,_⟩ => Empty.elim k,by simp⟩
  | succ n h =>
    rw [Nat.lt_succ_iff,le_iff_lt_or_eq,← h]
    constructor
    · rintro ⟨k|k,rfl⟩
      · exact .inl ⟨k,rfl⟩
      · exact .inr rfl
    · rintro (⟨k,rfl⟩|rfl)
      · exact ⟨.inl k,rfl⟩
      · exact ⟨.inr (),rfl⟩

theorem row_inj (n : ℕ) : Function.Injective (row n).lab := by
  induction n with
  | zero => exact fun k => Empty.elim k
  | succ n h =>
    have d (i) : (row n).lab i ≠ n := ((row_range n _).mp ⟨i,rfl⟩).ne
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (h e)
    · exact (d _ e).elim
    · exact (d _ e.symm).elim
    · rfl

def ofPack (D : BatteryPack (fun _ : ℕ => x.obj) P) : Tower x P where
  s n := (row n).relabel (fun _ => ())
  b n := ⟨(row n).lab,row_inj n⟩
  covers n _ h := (row_range n _).mpr h
  port n := D.get (row n) (row_inj n)
  step n := (Emb.inl (row n) (.leaf n)).relabel (fun _ => ())
  lab _ _ := rfl
  next n := by
    rw [Emb.port_relabel]
    exact D.get_extend (.inl ..) _ _

end Tower
end Drum

@[instance_reducible, expose] public def Env.slot (T : Env (Rotor Λ) B) (k : ℕ) : Tuple Λ B :=
  ⟨T.obj, fun l => T.act (Rotor.tag k [l])⟩

open Drum

public theorem exists_pin [Abel B] [Measured B] [TensorMeasured B]
    (hb : BatterySequences B) (x : Tuple Λ B) (hx : len B x.obj = 1) :
    ∃ T : Env (Rotor Λ) B, T.mass = 1 ∧ Nonempty (HalfPair T) ∧
      ∃ P : B, (x.right P).Same (T.slot 0) := by
  obtain ⟨V,hV,⟨D⟩⟩ := BatteryPack.exists_pack (fun _ : ℕ => x.obj) (fun _ => hx) hb
  let t : Tower x V := Tower.ofPack D
  refine ⟨t.double.env, ?_, ⟨⟨t.env,hV,.refl _,?_,?_⟩⟩, ?_⟩
  · change len B (V ⊗ₒ V) = 1
    rw [len_tObj,hV,mul_one]
  · intro r; rw [IsoA.refl_hom,Mor.seq_aid,Mor.aid_seq,t.even]; rfl
  · intro r; rw [IsoA.refl_hom,Mor.seq_aid,Mor.aid_seq,t.odd]; rfl
  · obtain ⟨p,h⟩ := t.double.port_zero
    obtain ⟨P,f,rfl⟩ := p.exists_mk
    exact ⟨P,f,fun l => (send_eq ..).mp (h l).symm⟩

end OAI.Probability.Langlands.Amal
