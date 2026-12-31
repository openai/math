module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosedBasic

/-!
# Lengths on predicate systems

Contravariance along homomorphisms. Lengths and rankings on subsystems and base change.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u

variable {C D : Ac.{u}} {G : Type} [AddCommGroup G]

namespace RawPP.Length

variable {S T : RawPP C} {X : C}

/-- Transfer a length along a homomorphism. -/
@[instance_reducible] def comp (L : T.Length G) (f : S.Hom T) : S.Length G where
  val p := L (f p)
  bot := by
    intro X
    rw [f.app_bot, bot]
  add g p := by rw [f.app_inf, f.app_pre, f.app_bot, f.app_map, ← L.add]

@[simp] theorem comp_val (L : T.Length G) (f : S.Hom T) (p : S.pred X) :
    L.comp f p = L (f p) := rfl

theorem Mono.comp [LE G] {L : T.Length G} (h : L.Mono) (f : S.Hom T) :
    (L.comp f).Mono :=
  fun _ _ _ le => h (f.mono le)

theorem Strict.comp [LT G] {L : T.Length G} (h : L.Strict) {f : S.Hom T}
    (hf : ∀ {X}, Function.Injective (f.app (X := X))) : (L.comp f).Strict :=
  fun _ _ _ lt => h (f.mono.strictMono_of_injective hf lt)

/-- Restrict length along an additive functor. -/
@[instance_reducible] def pull (L : S.Length G) (F : AF D C) : (S.pull F).Length G where
  val p := L p
  bot := L.bot
  add f := L.add (F.map f)

theorem Mono.pull [LE G] {L : S.Length G} (h : L.Mono) (F : AF D C) :
    (L.pull F).Mono :=
  fun _ _ _ le => h le

theorem Strict.pull [LT G] {L : S.Length G} (h : L.Strict) (F : AF D C) :
    (L.pull F).Strict :=
  fun _ _ _ lt => h lt

end RawPP.Length

variable [PartialOrder G]

/-- Restrict ranked system along an additive functor. -/
@[instance_reducible] def RankPP.pull (S : RankPP C G) (F : AF D C) : RankPP D G where
  toPP := S.toPP.pull F
  len := S.len.pull F
  strict := RawPP.Length.Strict.pull S.strict F

/-- A subsystem as ranked system. -/
def RawPP.Closed.rankPP {S : RankPP C G} (U : S.Closed) : RankPP C G where
  toPP := U.pp
  len := S.len.comp U.incl
  strict := RawPP.Length.Strict.comp (f := U.incl) S.strict (fun e => U.incl_injective e)

end OAI.NumberTheory.Langlands
