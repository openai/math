module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Canonical
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification

/-!
# The action quotient of a simple site (FC:rec:groupoid, FC:over:quotient)

Formal descent step, assuming the torsor becomes trivial upstairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Deck

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] (S : Deck D G)

open TransLaw

private theorem fixed (h : SimpleSite D) {M : Type} [TopologicalSpace M] [MetrizableSpace M]
    (A : ActOn G M) (s : S.canonical.Section A) :
    ∃! m, (∀ g, A.ap g m = m) ∧ (∀ X x, s.val X x = m) := by
  obtain ⟨m,hm,_⟩ := h.constant (fun X => s.val (S.incl.obj X)) (by
    intro X Y f x
    have e := s.natural (S.incl.map f) x
    simpa using e)
  have v X x : s.val X x = m := hm (S.up X) x
  obtain ⟨X, ⟨x⟩⟩ := h.hasTest
  refine ⟨m, ⟨fun g => ?_, v⟩, fun _ h => (h.2 (S.incl.obj X) x).symm.trans (hm _ _)⟩
  have e := s.natural (S.shift g⁻¹ X) x
  rwa [canonical_trans, tag_shift, inv_inv, v, v] at e

variable [DiscreteTopology G] [MetrizableSpace H]


/-- A transport on the quotient trivialized upstairs necessarily reads by tags. -/
theorem read_tag (h : SimpleSite D) (T : TransLaw S.quot H)
    (ht : ∀ {X Y : D.Test} (f : X ⟶ Y) x, T.trans (S.incl.map f) x = 1) :
    ∃ φ : G →ₜ* H, ∀ {X Y : S.quot.Test} (f : X ⟶ Y) x, T.trans f x = φ (S.tag f)⁻¹ := by
  choose c hc _ using fun g => h.constant (fun X => T.trans (S.shift g X)) (by
    intro X Y f x
    have e := congrArg (fun u => T.trans u x) (S.natural g f)
    simpa [ht] using e)
  have r (X Y : D.Test) (g) (f : S.incl.obj X ⟶ S.incl.obj Y) (hf : S.tag f = g) (x) :
      T.trans f x = c g := by
    obtain ⟨l,rfl⟩ := S.factor g f hf
    rw [trans_comp, ht, mul_one]
    exact hc g X x
  obtain ⟨X, ⟨x⟩⟩ := h.hasTest
  have c1 : c 1 = 1 := by
    rw [← r X X 1 (𝟙 _) (tag_id ..) x, trans_id]
  have cm a b : c (a * b) = c b * c a := by
    rw [← r X _ _ (S.shift b X ≫ S.shift a _) (by simp) x, trans_comp]
    rw [r X _ b _ (S.tag_shift _ _), r _ _ a _ (S.tag_shift _ _)]

  let φ : G →ₜ* H := {
    toFun g := c g⁻¹
    map_one' := by simp [c1]
    map_mul' := by intros; simp [cm]
    continuous_toFun := continuous_of_discreteTopology }
  refine ⟨φ, ?_⟩
  intro X Y f x
  change T.trans f x = c ((S.tag f)⁻¹⁻¹)
  rw [inv_inv]
  exact r (S.up X) (S.up Y) _ f rfl x

/-- Discrete universality after trivialization upstairs. -/
theorem universal_of_split (h : SimpleSite D)
    (split : ∀ {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [MetrizableSpace G] (P : Torsor S.quot G),
      ∃ p : (X : D.Test) → P.obj (S.incl.obj X),
        ∀ {X Y : D.Test} (f : X ⟶ Y), P.res (S.incl.map f) (p Y) = p X) :
    Universal S.canonical where
  fixed := S.fixed h
  versal P := by
    obtain ⟨p, hp⟩ := split P
    let q (X : S.quot.Test) := p (S.up X)
    obtain ⟨φ,hφ⟩ := S.read_tag h (P.law q) (by
      intro X Y f x
      change P.coord (p X) (P.res _ (p Y)) x = 1
      rw [hp, P.coord_self]
      rfl)
    refine ⟨φ, ⟨⟨q, ?_⟩⟩⟩
    intro X Y f
    have e : (S.canonical.push φ).trans f = (P.law q).trans f :=
      ContinuousMap.ext (fun x => (hφ f x).symm)
    rw [e]
    exact (P.frameLaw q).natural f

end Deck

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
