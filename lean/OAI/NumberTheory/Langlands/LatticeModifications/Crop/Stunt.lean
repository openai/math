module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Singer
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Signed stunt doubles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

section

open Rack

variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {P : Pool}
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {m : Micro} {v : Season Ω S P} {s : Side}

structure Stunt (m : Micro) (v : Season Ω S P) (s : Side)
    (f u : P.X → S A) : Prop extends Tint v s u where
  near {x} : P.active x → Near m (P.H x) (u x) (f x)
  tiny {t x y} : P.tiny t x y →
    Blur (reserve m) (microstep m * (P.H x*t)) (u x) (u y)

variable {f u : P.X → S A}

lemma Blur.act {r d : ℝ} {x y : S A} (h : Blur r d x y) (e : A.Iso B) :
    Blur r d (S.act e x) (S.act e y) :=
  h.map _ (S.gap_act e) (S.act_shift e)

lemma Blur.rightMul {r d : ℝ} {x y : S A} (h : Blur r d x y) (z : S B) :
    Blur r d (S.mul x z) (S.mul y z) :=
  h.map (fun w => S.mul w z) (fun _ _ => by simp) (fun _ _ => S.shift_mul ..)

lemma Stunt.act (h : Stunt m v s f u) (e : A.Iso B) (g : P.X → S B)
    (eq : ∀ x, S.act e (f x) = g x) :
    Stunt m v s g (fun x => S.act e (u x)) where
  toTint := h.toTint.act _
  near hx := by rw [← eq]; exact (h.near hx).act e
  tiny hxy := (h.tiny hxy).act e

def extra (q : Pad S) (f : P.X → S A) (x : P.X) :=
  S.mul (f x) (q.point P (P.H x))

lemma Stunt.more (h : Stunt m v s f u) (q : Pad S) :
    Stunt m v s (extra q f) (extra q u) where
  toTint := h.toTint.mul q.tint
  near hx := (h.near hx).rightMul _
  tiny hxy := by
    unfold extra
    rw [(P.tiny_level hxy).2.2]
    exact (h.tiny hxy).rightMul _

def Doubled (m : Micro) (v : Season Ω S P) (s : Side) (f : P.X → S A) : Prop :=
  ∃ (q : Pad S), ∃ u, Stunt m v s (extra q f) u

lemma Doubled.both {f' : P.X → S A} (h : Doubled m v .pos f) (k : Doubled m v .neg f') :
    ∃ (q : Pad S), ∃ u u', Stunt m v .pos (extra q f) u ∧ Stunt m v .neg (extra q f') u' := by
  obtain ⟨q,u,h⟩ := h
  obtain ⟨r,w,k⟩ := k
  refine ⟨q.pair r,_,_,(h.more r).act (.mulAssoc ..) _ ?_,(k.more q).act
    ((Row.Iso.mulAssoc ..).trans ((Row.Iso.refl _).mul (.mulComm ..))) _ ?_⟩
  · intro x
    rw [extra,extra,extra,S.act_mulAssoc,Pad.point_pair]
  · intro x
    rw [extra,extra,extra,S.act_trans,S.act_mulAssoc,S.act_mul,S.act_refl,S.act_mulComm,
      Pad.point_pair]

end

class StuntAPI [GenericKit.{0}] [LMS.CompletionTheory.{0}] : Prop where
  doubled
    {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] (q : Singer R p C)
    {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    {P : Pool} {v : Season Ω (FB.system C) P} {L : Lab K} (s : Rack.Side)
    {m : Micro} {c : ℝ} {f : P.X → EN.State q.geo L} :
    Massive m → Dye (q.ink v) c 1 (tolerance m) f →
      Doubled m v s (fun x => q.sing (f x))

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
