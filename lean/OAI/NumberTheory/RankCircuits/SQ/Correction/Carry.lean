/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Correction.Data

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Correction

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

abbrev Port.Map (P Q : q.Port H) := ∀ i, P.atPrime i ⟶ₕ Q.atPrime i

variable {P Q R : q.Port H}

/-- A cold map visible on ports: specialises on all remote primes
and acts compatibly on their observations. -/
structure Carries (a : W.Bundle X X') (n : P.Sensor X')
    (b : W.Bundle Y Y') (m : Q.Sensor Y') (f : X ⟶ₕ Y) (g : P.Map Q) : Prop where
  compat (i : q.Idx) : ∃ f', a.Spec b (q.prime i) f f' ∧
    (g i).comp (n i) = (m i).comp f'
  legal : Legal g := by legal
  legal_left : Legal n := by legal
  legal_right : Legal m := by legal

variable {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'}
  {n : P.Sensor X'} {m : Q.Sensor Y'} {l : R.Sensor Z'}
  {f : X ⟶ₕ Y} {g : P.Map Q} {f₂ : Y ⟶ₕ Z} {g₂ : Q.Map R}

variable (q)

/-- Sum of raw refunds spent remotely. -/
def credit (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) : G.R :=
  Scale.sum fun i : q.Idx => a.refund b f U V (q.prime i)

@[legal] theorem legal_credit : Legal (@credit G _ C _ H t W q) := by
  unfold credit; legal

theorem prime_inj : Function.Injective q.prime := fun _ _ => ival_inj

theorem exists_prime {p : HPrime} (hp : p ∈ q.remote) : ∃ i, q.prime i = p :=
  ⟨isub p (HFinset.mem_pred.mpr hp), ival_isub ..⟩

theorem sum_remote {r : HPrime → G.R} (hr : Legal r) :
    Scale.sum (fun i : q.Idx => r (q.prime i)) = Scale.sumOn q.remote r := by
  refine Scale.sumOn_bij q.prime (by legal) (fun i _ => q.in_remote i)
    (fun _ _ _ _ h => q.prime_inj h) ?_ hr (fun _ _ => rfl)
  intro p hp
  obtain ⟨i,h⟩ := q.exists_prime hp
  exact ⟨i, by simp, h⟩

theorem credit_add (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    Scale.sumOn q.roof.pays (a.refund b f U V) + q.credit a b f U V = a.rebate b f U V := by
  rw [credit, sum_remote _ (a.legal_refund_p b f U V)]
  exact Scale.sumOn_sdiff (f := a.refund b f U V) (a.legal_refund_p b f U V) q.subset

theorem credit_le (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    q.credit a b f U V ≤ a.rebate b f U V := by
  rw [← q.credit_add]
  exact le_add_of_nonneg_left (Scale.sumOn_nonneg (f := a.refund b f U V) _ (a.legal_refund_p b f U V)
    fun p _ => a.refund_nonneg b f U V p)

variable {q} [W.Sound]

namespace Port

variable (P) (a : W.Bundle X X') (n : P.Sensor X')

theorem peek_bot (i : q.Idx) : P.peek a n ⊥ i = ⊥ := by
  rw [peek, a.red_bot (q.mem i), Hom.image_bot]

theorem peek_mono (i : q.Idx) {U U' : X.Sub} (h : U ≤ U') : P.peek a n U i ≤ P.peek a n U' i :=
  (n i).image_mono (a.red_mono (q.mem i) h)

theorem peek_leak (U U' : X.Sub) (i : q.Idx) :
    (P.peek a n U i).leak (P.peek a n U' i) ≤ G.res t.bar * U.leak U' :=
  ((n i).leak_image_le _ _).trans (a.red_leak (q.mem i) U U')

theorem read_bot : P.read a n ⊥ = ⊥ := by
  rw [read, show P.peek a n ⊥ = fun _ => ⊥ from funext (P.peek_bot a n), Sub.pi_bot]

theorem read_mono (hn : Legal n := by legal) : Monotone (P.read a n) := by
  have : Legal X' := a.legal_hot
  exact fun _ _ h => Sub.pi_mono (fun i => P.peek_mono a n i h)

theorem read_leak (U U' : X.Sub) (hn : Legal n := by legal) :
    (P.read a n U).leak (P.read a n U') ≤
      Scale.sum (fun _ : q.Idx => G.res t.bar * U.leak U') := by
  have : Legal X' := a.legal_hot
  rw [read, read, Sub.leak_pi (P.peek a n U) (P.peek a n U')]
  focus_sum; intro i; exact P.peek_leak a n U U' i

end Port

namespace Carries

theorem id (a : W.Bundle X X') (n : P.Sensor X') (hn : Legal n := by legal) :
    Carries a n a n (Hom.id _) (fun _ => Hom.id _) where
  compat i := ⟨_, a.spec_id (q.mem i), by simp⟩
  legal_left := hn
  legal_right := hn

theorem comp (h₂ : Carries b m c l f₂ g₂) (h : Carries a n b m f g) :
    Carries a n c l (f₂.comp f) (fun i => (g₂ i).comp (g i)) where
  compat i := by
    obtain ⟨f',s,e⟩ := h.compat i
    obtain ⟨f₂',s₂,e₂⟩ := h₂.compat i
    refine ⟨_, s₂.comp s, ?_⟩
    rw [Hom.comp_assoc, e, ← Hom.comp_assoc, e₂, Hom.comp_assoc]
  legal := by
    have hg : Legal g := h.legal
    have hg₂ : Legal g₂ := h₂.legal
    legal
  legal_left := h.legal_left
  legal_right := h₂.legal_right

variable (h : Carries a n b m f g) (U : X.Sub) (V : Y.Sub)
include h

theorem image_peek (i : q.Idx) :
    (g i).image (P.peek a n U i) ≤ Q.peek b m (f.image U) i := by
  obtain ⟨f',s,e⟩ := h.compat i
  rw [Port.peek, Port.peek, ← Hom.image_comp, e, Hom.image_comp]
  exact (m i).image_mono (s.red_image U)

theorem pass_peek (i : q.Idx) :
    (Q.peek b m (f.pass U V) i).leak ((g i).pass (P.peek a n U i) (Q.peek b m V i))
      ≤ a.refund b f U V (q.prime i) := by
  obtain ⟨f',s,e⟩ := h.compat i
  rw [s.refund_eq]
  unfold Port.peek Hom.pass
  rw [← Hom.image_comp, e, Hom.image_comp, ← Hom.image_sup]
  exact (m i).leak_image_le _ _

theorem image : (Hom.block g).image (P.read a n U) ≤ Q.read b m (f.image U) := by
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  have : Legal n := h.legal_left
  have : Legal m := h.legal_right
  have : Legal g := h.legal
  rw [Port.read, Hom.image_block_pi (g := g) (U := P.peek a n U)]
  exact Sub.pi_mono (h.image_peek U)

theorem stop :
    P.read a n (f.stop U V) ≤ (Hom.block g).stop (P.read a n U) (Q.read b m V) :=
  le_inf (P.read_mono a n h.legal_left (f.stop_le U V)) (Hom.image_le.mp
    ((h.image _).trans (Q.read_mono b m h.legal_right (f.image_stop U V))))

theorem pass_le :
    (Hom.block g).pass (P.read a n U) (Q.read b m V) ≤ Q.read b m (f.pass U V) :=
  sup_le ((h.image U).trans (Q.read_mono b m h.legal_right (f.image_le_pass U V)))
    (Q.read_mono b m h.legal_right (f.le_pass U V))

omit [W.Sound] in
theorem pass_eq :
    (Q.read b m (f.pass U V)).leak ((Hom.block g).pass (P.read a n U) (Q.read b m V)) =
      Scale.sum (fun i => (Q.peek b m (f.pass U V) i).leak
        ((g i).pass (P.peek a n U i) (Q.peek b m V i))) := by
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  have : Legal n := h.legal_left
  have : Legal m := h.legal_right
  have : Legal g := h.legal
  rw [← Sub.leak_pi _ _]
  congr 1
  unfold Hom.pass Port.read
  rw [Hom.image_block_pi (g := g) (U := P.peek a n U)]
  exact (Sub.pi_sup).symm

theorem pass :
    (Q.read b m (f.pass U V)).leak ((Hom.block g).pass (P.read a n U) (Q.read b m V))
      ≤ q.credit a b f U V := by
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  have : Legal n := h.legal_left
  have : Legal m := h.legal_right
  have : Legal g := h.legal
  rw [h.pass_eq, credit]
  focus_sum
  exact h.pass_peek U V

theorem leak_image :
    (Q.read b m (f.image U)).leak ((Hom.block g).image (P.read a n U))
      ≤ q.credit a b f U ⊥ := by
  simpa only [Hom.pass, Port.read_bot, sup_bot_eq] using h.pass U ⊥

/-- Charging arbitrary masks by remote refunds. -/
theorem grade (M : P.total.Sub) (N : Q.total.Sub) :
    (P.read a n (f.stop U V)).leak ((Hom.block g).stop M N)
      + (Q.read b m (f.pass U V)).leak ((Hom.block g).pass M N)
    ≤ (P.read a n U).leak M + (Q.read b m V).leak N + q.credit a b f U V := by
  cash only [Sub.leak_mono_left (h.stop U V) ((Hom.block g).stop M N), h.pass U V,
    (Q.read b m (f.pass U V)).leak_triangle
      ((Hom.block g).pass (P.read a n U) (Q.read b m V)) ((Hom.block g).pass M N),
    (Hom.block g).leak_stop_pass (P.read a n U) M (Q.read b m V) N]

end Carries


end OAI.NumberTheory.RankCircuits.SQ.Correction
