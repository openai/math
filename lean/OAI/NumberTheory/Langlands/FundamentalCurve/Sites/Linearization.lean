module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Product
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.TimeLift

/-!
# Flow linearizations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {G H K J : Type}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [Group J] [TopologicalSpace J]
variable {σ : Sheeting G S} {τ : Sheeting K T} {s : S} {t : T}
variable {i : H →ₜ* G} {k' : J →ₜ* K}
variable {ι j : Type} [Fintype ι] [Fintype j] [DecidableEq ι] [DecidableEq j]

theorem SheetRep.cabin_injective :
    Function.Injective (cabin (σ := σ) (ι := ι)) :=
  fun _ _ e => SheetRep.ext fun g s => congrArg (fun f => (f g).mat s) e

theorem SheetBundle.cabin_injective {P : Sheet D S} :
    Function.Injective (cabin (P := P) (ι := ι)) :=
  fun _ _ e => SheetBundle.ext fun a x s => congrArg (fun L => (L.trans a x).mat s) e

variable {L : TransLaw D G}

theorem Universal.bundle_injective [Finite S] (u : Universal L) :
    Function.Injective (fun V : SheetRep σ ι => V.bundle L) :=
  fun _ _ e => SheetRep.cabin_injective (u.push_injective (congrArg SheetBundle.cabin e))

namespace TimeLift

variable {M : Type} [Group M] (l : TimeLift M L)

abbrev timed (σ : Sheeting G S) : Sheet l.deck.quot S :=
  l.flow.push (σ.withTime (Disc M))

/-- Linearity with respect to flow is descent for the flow quotient:
the bundle is equipped with transitions on all time arrows, satisfying
the composition law and restricting to the given transitions on ordinary
arrows. The bundle on the quotient is written on the lifted sheet. -/
def Linearizes (B : SheetBundle (L.push σ) ι) (W : SheetBundle (l.timed σ) ι) : Prop :=
  W.cabin.pull l.deck.incl = B.cabin


theorem bundle_linearizes (V : SheetRep (σ.withTime (Disc M)) ι) :
    l.Linearizes (V.noTime.bundle L) (V.bundle l.flow) :=
  l.push_pull V.cabin

variable [IsSite D] [Finite S]

theorem linearizes_iff (u : Universal L) (V : SheetRep σ ι)
    (W : SheetBundle (l.timed σ) ι) :
    l.Linearizes (V.bundle L) W ↔
      ∃ U : SheetRep (σ.withTime (Disc M)) ι, U.noTime = V ∧ W = U.bundle l.flow := by
  constructor
  · intro h
    obtain ⟨ψ,eψ,e⟩ := (l.classify u V.cabin W.cabin).mp h
    have perm : Cabin.permHom.comp ψ = σ.withTime (Disc M) :=
      (l.universal u).push_injective (congrArg (fun N => N.push Cabin.permHom) e)
    obtain ⟨U,eU,-⟩ := SheetRep.of_cabin ψ (σ := σ.withTime (Disc M))
      (fun g => DFunLike.congr_fun perm g)
    rw [← eU] at e eψ
    exact ⟨U, SheetRep.cabin_injective eψ, SheetBundle.cabin_injective e.symm⟩
  · rintro ⟨U,rfl,rfl⟩
    exact bundle_linearizes ..


variable [IsTopologicalGroup G]

/-- Exact bijection for linearizations of a fixed coefficient. The domain is
extensions of the fiber representation, equivalently (FrameRep.extensions)
abstract time actions commuting with the fiber representation. -/
def linearizations (u : Universal L) (p : IsSheetStab σ s i) (c : CrossSection σ s)
    (ρ : FrameRep H ι) :
    {ρ' : FrameRep (H × Disc M) ι // ρ'.comp (.inl _ _) = ρ} ≃
      {W // l.Linearizes ((c.spread p ρ).bundle L) W} :=
  let F := (c.withTime (Disc M)).spread (p.withTime (Disc M))
  Equiv.ofBijective
    (fun a => ⟨(F a.val).bundle l.flow,
      (l.linearizes_iff u _ _).mpr ⟨_, (c.noTime_eq p ρ _).mpr ⟨a.val, a.property,rfl⟩, rfl⟩⟩)
    (by
      constructor
      · intro a b e
        have e' : F a.val = F b.val :=
          (l.universal u).bundle_injective (congrArg Subtype.val e)
        apply Subtype.ext
        simpa only [F, CrossSection.fiber_spread] using
          congrArg (fun V => V.fiber (p.withTime (Disc M))) e'
      · rintro ⟨W,h⟩
        obtain ⟨U,hU,rfl⟩ := (l.linearizes_iff u _ _).mp h
        obtain ⟨τ,hτ,rfl⟩ := (c.noTime_eq p ρ _).mp hU
        exact ⟨⟨τ,hτ⟩,rfl⟩)


theorem linearizations_apply (u : Universal L) (p : IsSheetStab σ s i)
    (c : CrossSection σ s) (ρ : FrameRep H ι) (a) :
    (l.linearizations u p c ρ a).val =
      ((c.withTime (Disc M)).spread (p.withTime (Disc M)) a.val).bundle l.flow := rfl

end TimeLift

/-- Time extra action on spread sheet representations is constant on all sheets. -/
theorem CrossSection.spread_time [IsTopologicalGroup G] [IsTopologicalGroup K]
    (c : CrossSection σ s) (p : IsSheetStab σ s i) (ρ : FrameRep (H × K) ι)
    (x : K) (t) :
    ((c.withTime K).spread (p.withTime K) ρ).mat (1,x) t = ρ (1,x) := by
  rw [c.withTime_mat p, back_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
