module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Canonical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckUniversal

/-!
# Universal transport: uniqueness, arrows, and the deck criterion

Core conclusions from universal transport (FC rec:groupoid and first clause of
rec:topology).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}


variable {G H : Type} [Group G] [Group H]
variable [IsSite D]

theorem Deck.universal (S : Deck D G) (h : SimpleSite D) : S.UniversalDiscrete := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  apply S.universal_of_split h
  intro _ _ _ _ _ P
  exact h.section_exists (P.pull S.incl)

namespace Universal

open TransLaw
variable [TopologicalSpace G] {S : TransLaw D G}
variable [TopologicalSpace H] [IsTopologicalGroup H] [MetrizableSpace H] {T : TransLaw D H}

/-- Universal transports map to every transport. Together with `Universal.translate`,
precisely a torsor's worth of choices. -/
theorem hasMap (hs : Universal S) : Nonempty (Map S T) := by
  obtain ⟨φ, ⟨p⟩⟩ := hs.versal T.torsor
  exact ⟨φ, (p.change T.frame).val, (p.change T.frame).natural⟩

variable [IsTopologicalGroup G] [MetrizableSpace G]

omit [IsTopologicalGroup H] [MetrizableSpace H] in
private theorem left (hs : Universal S) (ht : Universal T) (a : Map S T) :
    ∃ b : Map T S, b.comp a = S.idMap := by
  obtain ⟨X, ⟨x⟩⟩ := hs.hasTest
  obtain ⟨b₀⟩ := ht.hasMap (T := S)
  let c := (b₀.val X x * b₀.phi (a.val X x))⁻¹
  let b := b₀.translate c
  have e : b.val X x * b.phi (a.val X x) = 1 := by
    change b₀.val X x * c * (c⁻¹ * b₀.phi _ * c) = _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
    exact mul_inv_cancel _
  exact ⟨b, hs.map_ext _ _ x e⟩

/-- Maps of universal transports are automatically isomorphisms. -/
theorem inverse (hs : Universal S) (ht : Universal T) (a : Map S T) :
    ∃ b : Map T S, b.comp a = S.idMap ∧ a.comp b = T.idMap := by
  obtain ⟨b, hb⟩ := hs.left ht a
  obtain ⟨c, hc⟩ := ht.left hs b
  obtain ⟨X, ⟨x⟩⟩ := hs.hasTest
  have phi : Function.Surjective a.phi := by
    have ba (z) : b.phi (a.phi z) = z := congrArg (fun m => m.phi z) hb
    have cb (z) : c.phi (b.phi z) = z := congrArg (fun m => m.phi z) hc
    intro h
    exact ⟨b.phi h, Function.LeftInverse.injective cb (ba _)⟩
  refine ⟨b, hb, ht.map_ext _ _ x ?_⟩
  have ab (h) : a.phi (b.phi h) = h := by
    obtain ⟨g, rfl⟩ := phi h
    exact congrArg a.phi (congrArg (fun m => m.phi g) hb)
  have e : b.val X x * b.phi (a.val X x) = 1 := congrArg (fun m => m.val X x) hb
  change a.val X x * a.phi (b.val X x) = 1
  rw [← ab (a.val X x), ← map_mul, mul_eq_one_comm.mp e, map_one]

end Universal

namespace TransLaw

variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H]
variable (S : TransLaw D G) {φ ψ χ : G →ₜ* H}

/-- Object of the torsor groupoid associated to a homomorphism. -/
abbrev standard (φ : G →ₜ* H) := (S.push φ).torsor

/-- A conjugator acts by left multiplication. -/
def arrow (c : H) (h : ∀ g, c * φ g = ψ g * c) :
    (S.standard φ).Hom (S.standard ψ) where
  app v := ⟨.const _ c * v.down⟩
  natural f v := ULift.ext _ _ (ContinuousMap.ext fun x => by
    change c * (φ (S.trans f x) * _) = ψ (S.trans f x) * (c * _)
    rw [← mul_assoc, h, mul_assoc])
  eqvt _ _ := ULift.ext _ _ (mul_assoc _ _ _).symm

theorem arrow_id (v : (S.standard φ).obj X) :
    (S.arrow (ψ := φ) 1 (by simp)).app v = v :=
  ULift.ext _ _ (one_mul _)

theorem arrow_comp (c d : H) (hc hd) (v : (S.standard φ).obj X) :
    (S.arrow (φ := ψ) (ψ := χ) d hd).app ((S.arrow c hc).app v) =
      (S.arrow (ψ := χ) (d * c)
        (fun g => by rw [mul_assoc, hc, ← mul_assoc, hd, mul_assoc])).app v :=
  ULift.ext _ _ (ContinuousMap.ext fun _ => (mul_assoc _ _ _).symm)

theorem arrows [MetrizableSpace H] (hs : Universal S)
    (a : (S.standard φ).Hom (S.standard ψ)) :
    ∃! c, ∃ h, S.arrow c h = a := by
  let p (X : D.Test) : (S.standard φ).obj X := ⟨1⟩
  have ha (X) (v : (S.standard φ).obj X) :
      (a.app v).down = (a.app (p X)).down * v.down := by
    have e := a.eqvt (p X) v.down
    rw [show (S.standard φ).act (p X) v.down = v from ULift.ext _ _ (one_mul _)] at e
    exact congrArg ULift.down e
  let m : (S.push φ).Hom (S.push ψ) := {
    val X := (a.app (p X)).down
    natural := by
      intro X Y f x
      have e := a.natural f (p Y)
      replace e := congrArg ULift.down e
      rw [ha] at e
      replace e := DFunLike.congr_fun e x
      change _ * ((S.push φ).trans f x * 1) = _ at e
      rw [mul_one] at e
      exact e }
  obtain ⟨c, ⟨hc, hv⟩, _⟩ := hs.conjugator m
  have ea : S.arrow c hc = a := by
    refine Torsor.Hom.ext ?_
    funext X v
    apply ULift.ext
    rw [ha]
    exact congrArg (· * v.down) (ContinuousMap.ext (hv X)).symm
  obtain ⟨X, ⟨x⟩⟩ := hs.hasTest
  refine ⟨c, ⟨hc, ea⟩, ?_⟩
  rintro d ⟨hd, ed⟩
  exact mul_right_cancel (congrArg (fun b => (b.app (p X)).down x) (ed.trans ea.symm))

theorem essSurj [MetrizableSpace H] (hs : Universal S) (P : Torsor D H) :
    ∃ (φ : G →ₜ* H) (a : (S.standard φ).Hom P) (b : P.Hom (S.standard φ)),
      (∀ {X : D.Test} (v : (S.standard φ).obj X), b.app (a.app v) = v) ∧
      (∀ {X : D.Test} (v : P.obj X), a.app (b.app v) = v) := by
  obtain ⟨φ, ⟨p⟩⟩ := hs.versal P
  exact ⟨φ, (S.push φ).frame.send p, p.send _, fun _ => Torsor.Frame.send_send ..,
    fun _ => Torsor.Frame.send_send ..⟩

end TransLaw

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
