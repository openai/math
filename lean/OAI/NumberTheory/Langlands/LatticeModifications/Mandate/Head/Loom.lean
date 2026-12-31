module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula

/-!
# Lifts and clearance on a unary dial at a head

We formulate a coordinate lifting budget on a face; a valid dial and
clearance lifts will be read off from it. This is at a single head;
the budget quantities on related shapes/rules may be chosen uniformly
via Clearance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


namespace Head

variable (H : Head P)

abbrev shape := P.s.q.form H.neutral

abbrev scene (h : P.Good) : Stage l :=
  ⟨P.s.q.shape,h.sane.ordinary,H.neutral false⟩

abbrev dial (G : Face) : Dial H.shape G :=
  P.s.q.dial H.neutral G (P.t.sched.paint G)

structure Permit {G : Face} (w : G → ℚ) (κ r : ℝ) (u : H.shape.Panel → G → ℝ) : Prop where
  pos : 0 < r
  backs : H.shape.ValidWidth ((H.dial G).width (fun i => w i) - (r / κ) • H.shape.principal)
  lifts : (H.dial G).Lifts u
  bounds (j i) : |r * u j i| ≤ w i

abbrev Covers {G : Face} (w : G → ℚ) (κ r : ℝ) :=
  ∃ u, H.Permit w κ r u

lemma brackets (h : P.Good) {G : Face} (hg : G ⊆ P.F) :
    P.s.q.Brackets G (P.t.sched.paint G) :=
  P.s.q.brackets_paint _ _ (fun _ hi => ⟨h.strict (hg hi) _,h.spread (hg hi)⟩)


lemma dial_width (h : P.Good) (G : Face) (x) :
    (H.dial G).width x = (H.scene h).arrange (P.span G x) := by
  have e : S.clock.bleed (P.t.sched.paint G x) = P.polar G x :=
    S.clock.bleed_tint (fun i : G => P.t.side i) _ _
  funext j
  erw [dial, FieldSetup.Scope.Quake.dial_width, e]
  rfl

lemma Permit.valid {H : Head P} {G : Face} {w : G → ℚ} {κ r u} (a : H.Permit w κ r u)
    (h : P.Good) (hg : G ⊆ P.F) (hn : G.Nonempty) :
    (H.dial G).Valid := by
  obtain ⟨M,hM⟩ := Set.finite_range (fun i : G => (w i : ℝ) / r) |>.bddAbove
  refine P.s.q.dial_valid _ h.sane.ordinary hn (brackets h hg) (M := M) ?_
  intro j
  refine ⟨u j, ?_, fun i => ?_⟩
  · rw [a.lifts j]
    ext k
    rw [Pi.single_apply]
    simp [Regalia.kronecker]
  · apply le_trans _ (show (w i : ℝ) / r ≤ M from hM ⟨i,rfl⟩)
    rw [le_div_iff₀' a.pos]
    simpa only [abs_mul, abs_of_pos a.pos] using a.bounds j i


lemma scene_eq (h : P.Good) {s : Stage l} (hs : P.s.q.shape = s.q) :
    H.scene h = s :=
  Stage.ext hs

lemma cover (h : P.Good) {s : Stage l} (hs : P.s.q.shape = s.q)
    {G : Face} {w : G → ℚ} {κ r : ℝ} (hr : 0 < r)
    (ha :
      s.shape.ValidWidth
        (s.arrange (P.span G (fun i => w i)) - (r / κ) • s.shape.principal) ∧
      ∃ u : s.shape.Panel → G → ℝ, ∀ j,
        s.arrange (P.span G (u j)) = Regalia.kronecker j ∧
        ∀ i, |r * u j i| ≤ w i) :
    H.Covers w κ r := by
  have e := H.scene_eq h hs
  subst s
  obtain ⟨hw,u,hu⟩ := ha
  exact ⟨u,hr,by rw [H.dial_width h]; exact hw,
    fun j => (H.dial_width h _ _).trans (hu j).1,
    fun j => (hu j).2⟩

end Head
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
