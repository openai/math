module

public import OAI.NumberTheory.Langlands.LatticeModifications.Realm
public import OAI.NumberTheory.Langlands.LatticeModifications.SpringAPI.Temperate

/-!
# Growing unary crowns for live fees

Polynomial substitution with the finer tag ranges included in the
coarser. No exactness of tags required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type}

namespace Signet

open ArithmeticGeometry.Langlands
open Polynomial

/-- Effective through-depth (in the same units as parameter depth). -/
def radius (b : Signet l I) (i : I) (j : S.clock.Panel) : WithTop ℝ :=
  (b.N i j).elim ⊤ fun n => ↑(b.depth * n.val)

def reachesParam {G : Ground} (K : FieldOver G) (s t : unitBall K.K) : Prop :=
  ∃ f : G.k[X], s = aeval t f

lemma springs_scale {G : Ground} {K : FieldOver G} (h : K.Temperate)
    {t : unitBall K.K} (ht : ‖t‖ < 1)
    {q : ℚ} (e : (t : K.K) = K.scale q) :
    ∃ (s : K.Spring) (i : ℕ), reachesParam K t (s.t i) := by
  change ‖(t:K.K)‖ < 1 at ht
  rw [e, K.norm_scale, ← pRad_zero G.p, pRad_lt_pRad] at ht
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast ht.le)
  obtain ⟨s,-,et⟩ := h ⟨q.den,q.den_pos⟩
  have pow (n : ℕ) (r : ℚ) : K.scale r ^ n = K.scale (n*r) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,K.scale_add]
  refine ⟨s,0,X ^ q.num.toNat,?_⟩
  rw [map_pow,aeval_X]
  apply Subtype.ext
  change (t:K.K) = (s.t 0:K.K) ^ _
  change (s.t 0 : K.K) = K.scale (q.den:ℚ)⁻¹ at et
  rw [et,pow,e,show (q.num.toNat:ℚ) = (q.num:ℚ) by exact_mod_cast Int.toNat_of_nonneg hn,
    ← div_eq_mul_inv,q.num_div_den]

/-- Working up a tower inherited from a good coordinate. -/
def Funded (b : Signet l I) : Prop :=
  ∃ (s : l.field.Spring) (i : ℕ), reachesParam l.field b.t (s.t i)

lemma funded_scale [SpringAPI] (b : Signet l I) {q : ℚ}
    (e : (b.t : l.field.K) = l.field.scale q) : b.Funded :=
  springs_scale (SpringAPI.temperate _) b.small e

/-- Ramified change and narrowing of allowable tags.
The fact that both fit a common tag ensures polynomial congruences,
by testing on the classical parameter. -/
structure Duct (b b' : Signet l I) : Prop where
  param : reachesParam l.field b.t b'.t
  fits : ∃ z, b.Fits z ∧ b'.Fits z
  radius (i j) : b.radius i j ≤ b'.radius i j

end Signet

namespace Crown
variable [Fintype I] [DecidableEq I] {g : Rise l I} {D D' : Diadem g}

/-- Can represent a live fee at the larger crown, still live at this width. -/
def Unfurls (k : Crown D) (k' : Crown D') : Prop :=
  ∀ {σ} (w : g.Wheel σ) ⦃x a⦄, (k.O w).Live x a →
    ∃ a', (k'.O w).Live x a' ∧ ∀ P d, a (k.seat P d) = a' (k'.seat P d)

end Crown

lemma Crown.Unfurls.unary {g : Rise l Unit} {D D' : Diadem g}
    {k : Crown D} {k' : Crown D'} (h : k.Unfurls k')
    {x a} (ha : k.province.O.Live x a) :
    ∃ a', k'.province.O.Live x a' ∧
      ∀ (q : l.Quake), q.shape = g.y () → ∀ y,
        a (k.province.site q y) = a' (k'.province.site q y) := by
  obtain ⟨a',ha',e⟩ := h g.one ha
  refine ⟨_,ha',fun q hq y => ?_⟩
  rw [k.province_site_of q hq, k'.province_site_of q hq]
  exact e _ _

class DuctAPI (l : S.Scope p) : Prop where
  unfurls {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I} {D D' : Diadem g}
    (k : Crown D) (k' : Crown D') :
    g.Ordinary → D.floor = D'.floor → D.stamp.Duct D'.stamp → k.Unfurls k'

alias Crown.unfurls := DuctAPI.unfurls

end OAI.NumberTheory.Langlands.LatticeModifications
