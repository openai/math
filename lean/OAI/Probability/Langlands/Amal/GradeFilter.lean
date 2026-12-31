module

public import OAI.Probability.Langlands.Amal.Grade
public import OAI.Probability.Langlands.Amal.Half
public import OAI.Probability.Langlands.Amal.Pins
import OAI.Probability.Langlands.Amal.Tuple.Filtered
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Grade is filtered
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ


namespace Env

/-- Tuple on one (fixed) slot of a color. -/
@[instance_reducible] def letter (T : Env S A) (c : ℕ) : Tuple Λ A :=
  (T.pull (single c)).slot 0

theorem slot_odd (T : Env S A) (c : ℕ) :
    (T.letter c).Same ((T.pull od).letter c) := by
  obtain ⟨p,_,hp⟩ := Rotor.extend (Λ := Λ) 1 Function.injective_id.injOn odds.injective.injOn
  let R := T.pull (single c)
  let i : IsoA R.obj R.obj := ⟨R.act p.val,R.act p⁻¹.val,by simp [← mul],by simp [← mul]⟩
  refine ⟨i,fun l => ?_⟩
  have k := Rotor.place_conj (f := .refl _)
    (Rotor.tag_on (s := Set.Iio 1) Nat.zero_lt_one [l]) p (g := odds) hp
  rw [Rotor.place_refl] at k
  change R.act _ ≫ₐ R.act _ = R.act _ ≫ₐ T.act (place (fun _ => odds) (single c _))
  rw [← R.mul,k,R.mul,place_single]
  rfl

theorem Like.letter {T U : Env S A} (h : T.Like U) (c : ℕ) :
    (T.letter c).Same (U.letter c) :=
  let ⟨i,hi⟩ := h; ⟨i,fun _ => hi _⟩

end Env

variable [Abel A] [Measured A] [Tensor A] (W : World A)

private theorem shear_short (s : Shear Λ ℕ A) (T : Env S W.B) (c) :
    Tuple.Short ((s.sub W T).letter c) ((s.extended W T).letter c) ((s.quo W T).letter c) :=
  let R := s.extended W T
  ⟨_, _, fun _ => R.inter_shard _ (s.inv W T) _, fun _ => R.inter_shardQ _ (s.inv W T) _,
    (s.cut W T).short⟩

/-- The passive object can be chosen independently of the initial battery. -/
theorem grade_filter (r : Recipe Λ ℕ A) (c : ℕ) :
    ∃ P : W.B, ∀ T : Env S W.B, ((T.letter c).right P).Filtered ((grade W r T).letter c) := by
  induction r with
  | nil => exact ⟨_,fun T => .iso ((T.letter c).right_unit)⟩
  | cons a r ih =>
    obtain ⟨P,h⟩ := ih
    let X := W.j a.s.x; let Y := W.j a.p
    refine ⟨(X ⊗ₒ Y) ⊗ₒ P,fun T => ?_⟩
    have k := ((shear_short W a.s T c).map (tRight_exact Y)).map (tRight_exact P)
    have f := k.extend (h (a.child W T false)) (h (a.child W T true))
    exact f.pre ((((T.slot_odd c).right _).trans (Tuple.right_right _ _ _).symm).trans
      ((Tuple.right_right _ X Y).symm.right P))

namespace Env

omit [Abel A] [Measured A] in
theorem Peel.letter {R : Env Rtr A} {c} {T} (h : Peel R c T) :
    ∃ P : A, ((R.slot 0).right P).Same (T.letter c) := by
  obtain ⟨U,g,e⟩ := h
  refine ⟨U.obj, Tuple.Same.trans ?_ (((e.trans (like_braid ..)).symm).letter c)⟩
  refine ⟨.refl _,fun l => ?_⟩
  let r := Rotor.tag 0 [l]
  have k : U.act (single c r) = aid _ :=
    (g (y := 1) (fun _ hk => row_single_ne hk _)).trans U.one
  change R.act r ▷ₐ U.obj ≫ₐ aid _ = aid _ ≫ₐ R.act ((single c r).row c) ⊗ₐ U.act _
  rw [row_single_eq,k,Mor.aid_seq,Mor.seq_aid]

theorem Peel.thru {R : Env Rtr A} {c} {T} (h : Peel R c T) :
    Peel (R.thru W.j.toAF) c (T.thru W.j.toAF) := by
  obtain ⟨U,g,e⟩ := h
  exact ⟨U.thru W.j.toAF, fun _ _ h => congrArg W.j.map (g h),
    (e.thru _).trans (like_thru ..).symm⟩

end Env

variable [TensorMeasured A]

namespace Stock

open Grid

variable {W} (s : Stock Λ W)

def copy : Tuple Λ A := s.row.slot 0

/-- The input tuple sits on one distinguished slot in the true pin. -/
def Marks (x : Tuple Λ W.B) : Prop :=
  len W.B x.obj = 1 ∧ ∃ P : W.B, (x.right P).Same (s.pin.slot 0)

theorem copy_len : len A s.copy.obj = 1 := s.iid.base

variable {s} {x : Tuple Λ W.B}

theorem Marks.fixed (h : s.Marks x) (c : ℕ) :
    ∃ P : W.B, ((if c = 0 then x else s.copy.map W.j.toAF).right P).Same (s.fixed.letter c) := by
  have r := s.iid.read tail
  split
  · next e =>
    subst c
    have k : Env.Peel s.pin 0 s.fixed :=
      ⟨s.rest.thru W.j.toAF,
        fun _ _ h => congrArg W.j.map (r.uses (fun i hi =>
          h i (fun e => zero_not_tail (e ▸ hi)))),
        Env.like_braid ..⟩
    obtain ⟨P,p⟩ := h.2
    obtain ⟨Q,q⟩ := k.letter
    exact ⟨_, (x.right_right P Q).symm.trans ((p.right Q).trans q)⟩
  · next e =>
    have m : c ∈ Set.range tail :=
      ((union_range_tail.symm ▸ Set.mem_univ c : c ∈ ({0} : Set ℕ) ∪ Set.range tail) :
        c ∈ ({0} : Set ℕ) ∨ c ∈ Set.range tail).resolve_left e
    have k : Env.Peel (s.row.thru W.j.toAF) c s.fixed :=
      ((r.peel c m).thru W).second (fun _ _ h => congrArg s.pin.act (h 0 (Ne.symm e)))
    exact k.letter

theorem Marks.filter (h : s.Marks x) (r : Recipe Λ ℕ A) (c) (Y : W.B) :
    ∃ P : W.B, len W.B P = len W.B Y ∧
      ((if c = 0 then x else s.copy.map W.j.toAF).right P).Filtered
        (((grade W r s.fixed).letter c).right Y) := by
  obtain ⟨X,e⟩ := h.fixed c
  obtain ⟨Q,f⟩ := grade_filter W r c
  let z := if c = 0 then x else s.copy.map W.j.toAF
  have m : len W.B z.obj = 1 := by
    unfold z
    split
    · exact h.1
    · exact (W.scales.len_eq _).trans s.copy_len
  have k := ((((f s.fixed).pre (e.right Q)).pre (z.right_right X Q).symm).map
    (tRight_exact Y)).pre (z.right_right (X ⊗ₒ Q) Y).symm
  refine ⟨(X ⊗ₒ Q) ⊗ₒ Y,?_,k⟩
  let T := grade W r s.fixed
  have m' : len W.B T.obj = 1 := (grade_mass ..).trans s.fixed_mass
  have l : len W.B (z.obj ⊗ₒ ((X ⊗ₒ Q) ⊗ₒ Y)) = len W.B (T.obj ⊗ₒ Y) := k.len_eq
  rw [len_tObj z.obj, len_tObj T.obj,m,m',one_mul,one_mul] at l
  exact l

end Stock

end OAI.Probability.Langlands.Amal
