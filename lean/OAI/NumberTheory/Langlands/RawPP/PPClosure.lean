module

public import OAI.NumberTheory.Langlands.RawPP.Hom.PPImage
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Directed

/-!
# Subsystem generation and order
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP

universe u

variable {C : Ac.{u}} {S T : RawPP C} {X : C} {ι : Sort*}

theorem Hom.gc_image_comap (f : S.Hom T) : GaloisConnection f.image f.comap :=
  fun _ _ => image_le_iff

namespace Closed

theorem le_iff {U V : S.Closed} :
    U ≤ V ↔ ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → V.mem p := Iff.rfl

/-- Generate a predicate subsystem. -/
def span (s : ∀ {X}, S.pred X → Prop) : S.Closed :=
  sInf { U | ∀ ⦃X⦄ ⦃p : S.pred X⦄, s p → U.mem p }

theorem mem_span {s : ∀ {X}, S.pred X → Prop} {p : S.pred X} (hp : s p) :
    (span s).mem p :=
  fun _ h => h hp

theorem span_le {s : ∀ {X}, S.pred X → Prop} {U : S.Closed} :
    span s ≤ U ↔ ∀ ⦃X⦄ ⦃p : S.pred X⦄, s p → U.mem p :=
  ⟨fun h _ _ hp => h (mem_span hp), fun h => sInf_le h⟩

/-- Restrict a subsystem along an additive functor. -/
def pull {B : Ac.{u}} (U : S.Closed) (F : AF B C) : (S.pull F).Closed where
  mem := U.mem
  top := U.top
  bot := U.bot
  inf := U.inf
  sup := U.sup
  map f := U.map (F.map f)
  pre f := U.pre (F.map f)

theorem mem_iSup_of_directed [Nonempty ι] {U : ι → S.Closed} (hd : Directed (· ≤ ·) U)
    {p : S.pred X} :
    (⨆ i, U i).mem p ↔ ∃ i, (U i).mem p := by
  constructor
  · obtain ⟨i⟩ := ‹Nonempty ι›
    let V : S.Closed := {
      mem := fun p => ∃ i, (U i).mem p
      top := ⟨i, (U i).top⟩
      bot := ⟨i, (U i).bot⟩
      inf := by
        rintro _ _ _ ⟨i, hp⟩ ⟨j, hq⟩
        obtain ⟨k, hi, hj⟩ := hd i j
        exact ⟨k, (U k).inf (hi hp) (hj hq)⟩
      sup := by
        rintro _ _ _ ⟨i, hp⟩ ⟨j, hq⟩
        obtain ⟨k, hi, hj⟩ := hd i j
        exact ⟨k, (U k).sup (hi hp) (hj hq)⟩
      map := by
        rintro _ _ f _ ⟨i, hp⟩
        exact ⟨i, (U i).map f hp⟩
      pre := by
        rintro _ _ f _ ⟨i, hp⟩
        exact ⟨i, (U i).pre f hp⟩ }
    have h : (⨆ i, U i) ≤ V := iSup_le fun j _ _ hp => ⟨j, hp⟩
    exact fun hp => h hp
  · rintro ⟨i, hp⟩
    exact le_iSup U i hp

end Closed
end OAI.NumberTheory.Langlands.RawPP
