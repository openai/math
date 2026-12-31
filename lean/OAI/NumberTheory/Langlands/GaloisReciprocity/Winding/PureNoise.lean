module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PureMix
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Safe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.MarkLaw
import OAI.NumberTheory.Langlands.EN.ReadLine

/-!
# Trading a graph reading for a pure one

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith EN Lab

variable {R : Arith} [HaveSys] [R.Coherent] {N : Sky finiteKit R}
    (G : GLift N)

/-- Generic marker as a point. -/
abbrev inkPoint {D E : Lab finiteKit} (r : Piece D E) :=
  G.gen 1 (readLine N.gen r (Real.sqrt (Real.log (Nat.card E)))⁻¹)

/-- A gate from two registers. -/
def twoGate {A B C : Lab finiteKit} (g : Gate (A.prod B) C) :
    (G.row 1 A * G.row 1 B).Iso (G.row 1 C) :=
  ((G.regs 1).mulIso A B).trans ((G.regs 1).iso g)

lemma twoGate_act {A B C : Lab finiteKit} (g : Gate (A.prod B) C)
    {H : Geo finiteKit} (L : LMS R.B)
    (P : Print H L (G.regs 1).toSGFun 1)
    (x : State H A) (y : State H B) :
    L.act (twoGate G g) (L.mul (P x) (P y)) = P (push g (x ⊗ₑ y)) := by
  rw [twoGate,L.act_trans,P.map_push,P.map_tens]

variable (D E : ALab finiteKit)

omit [HaveSys] in
private lemma onto (r : Piece D.lab E.lab) (q : D → E)
    (h : ∀ x y : D, r x = r y ↔ q x = q y) :
    Function.Surjective q := by
  choose d hd using r.surjective
  have hi : Function.Injective (q ∘ d) := fun x y he => by
    simpa [hd] using (h _ _).mpr he
  exact Function.Surjective.of_comp (Finite.surjective_of_injective hi)

/-- Transporter at one label. The base gate uses the constant term
`a`; adjustment depends on the whole reading `a + A`. -/
lemma graph_catenary (r : Piece D.lab E.lab) (a A : D →+ E)
    (h : ∀ x y : D, r x = r y ↔ (a + A) x = (a + A) y) :
    Catenary (twoGate G (shear (A := D.lab) E ⟨a,trivial⟩))
      (inkPoint G (.all E.lab)) (inkPoint G r) (inkPoint G (graph D E A)) := by
  let g := shear (A := D.lab) E ⟨a,trivial⟩
  have : ∀ z : E, ∃ y, (a + A) y = -z := fun z => onto D E r _ h _
  choose d hd using this
  let f := ((Gate.swap D.lab E.lab).trans (shear D ⟨d,trivial⟩)).trans (.swap _ _)
  have ff (y : D) (z : E) : f (y,z) = (y + d z,z) := rfl
  have fg (y : D) (z : E) : graph D E A ((f.trans g) (y,z)) = (a + A) y := by
    change z + a (y + d z) + A (y + d z) = _
    rw [add_assoc,← AddMonoidHom.add_apply,map_add,hd]
    abel

  have ht : 0 ≤ (Real.sqrt (Real.log (Nat.card E)))⁻¹ := by positivity
  refine ⟨twoGate G (f.trans g), ?_, ?_, ?_⟩ <;> unfold inkPoint
  · rw [← (G.gen 1).map_zero, twoGate_act]
    congr 1
    rw [← readLine_empty _ E.lab _, ← readLine_prod]
    refine push_readLine _ _ _ _ ?_ ht
    rintro ⟨y,z⟩ ⟨y',z'⟩
    rw [fg,fg]
    change (r y,()) = (r y',()) ↔ _
    simp [h]
  · rw [← (G.gen 1).map_zero,twoGate_act,twoGate_act,push_trans]
    congr 2
    rw [← readLine_empty _ D.lab _,← readLine_prod]
    refine push_readLine _ _ _ _ ?_ ht
    rintro ⟨y,z⟩ ⟨y',z'⟩
    simp [ff]
  · rw [twoGate_act,twoGate_act,push_trans]
    congr 2
    rw [← readLine_prod]
    refine push_readLine _ _ _ _ ?_ ht
    rintro ⟨y,z⟩ ⟨y',z'⟩
    change (r y,z) = (r y',z') ↔
      (r (show D from y + d z),z) = (r (show D from y' + d z'),z')
    simp only [Prod.mk.injEq,h,map_add]
    by_cases he : z = z'
    · subst z'
      simp
    · simp [he]

variable {K : GField} [G.Sound]
    {p : Nat.Primes} {v : R.Place} {s : Specialization v} [s.Good]
    [R.NeutralTensor] {X : R.Bundle}
    {P : (K : GField) → Profile K.G → X.Cut}
    {C : Set K.G} {r : K.G → Piece D.lab E.lab}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {m : ℕ}

/-- It suffices to prove payment for graph markers with linear observation. -/
lemma Shelf.payment_of_graph (hr : HasRate N.gen 1)
    (hE : 1 < Nat.card E)
    (hk : ∀ σ τ, K.proj σ = K.proj τ → ρ.red m σ = ρ.red m τ)
    (hi : IsReading ρ m K C D E r)
    {b} {I : FBand b} {w a κ F : ℝ}
    (h : Shelf p s X w P) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hw : (coat I (cap C a)).mass ≤ w)
    (hp : ∀ (A : K.G → D →+ E) (u : Matrix ι ι (ZMod (ℓ^m)) →+ (D →+ E)),
      (∀ σ, A (K.proj σ) = u (ρ.red m σ)) →
      Payment s X ((markers G).bundle (D.prod E).lab) (P K) I
        (fun i => (markers G).mark (graph D E (A i⁻¹))) (cap C a) κ F) :
    Payment s X ((markers G).bundle D.lab) (P K) I
      (fun i => (markers G).mark (r i)) (cap C a) κ F := by
  obtain ⟨u,t,hread⟩ := hi
  choose l hl using K.surjective_proj
  let A i := u (ρ.red m (l i))
  have hA σ : A (K.proj σ) = u (ρ.red m σ) := congrArg u (hk _ _ (hl _))
  have hx : 0 < X.rank := by rw [h.rank]; exact h.width
  let q i := graph D E (A i⁻¹)
  let n := Piece.all E.lab

  refine Shelf.pure (X := X.row hx)
    (m := fun i => inkPoint G (r i)) (q := fun i => inkPoint G (q i))
    (n := inkPoint G n) (g := twoGate G (shear (A := D.lab) E ⟨t,trivial⟩))
    h (cap_nonneg _ ha) hκ hw (G.neutral ..) (G.neutral ..) (G.dim ..)
    (fun i => (mark_law G (r i) hr hE).trans (mark_law G (q i) hr hE).symm)
    (mark_clear G n) ?_ (hp A u hA)

  intro i hi
  have hmem : i ∈ C := by
    by_contra h0
    simp [cap,h0] at hi
  refine graph_catenary G D E (r i) t (A i⁻¹) ?_
  obtain ⟨σ,rfl⟩ := K.surjective_proj i
  rw [← map_inv,hA]
  exact hread σ hmem

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
