module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Bobbin
public import OAI.NumberTheory.RankCircuits.Bard.Press
public import OAI.NumberTheory.RankCircuits.Bard.Taut
public import OAI.NumberTheory.RankCircuits.Bard.Due

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele] [z.PitchEngine] [z.Printer] [z.Weld]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync MatTrop

variable {z} {r : Row} {t τ : ℝˢ} {x y : Vec} {F P X Y : z.Z.Pt}
local notation "g" => gS.v
local notation "ℰ" => z.harp.pitchAt r t
local notation "J" => z.harp.rateAt r t

variable (z r t) in
/-- Height and energy ready. -/
structure StringOn (F : z.Z.Pt) : Prop where
  clean : z.ClearHarp F
  rail : F.box (ρ baleCap)
  recital : z.Recital gS r t F

theorem StringOn.knock (h : z.StringOn r t F) (x : Vec) (a : TickSpan gS τ) :
    z.StringOn r t (z.harp.knock r t x τ F) where
  clean := h.clean.prox (((z.mute_tinDense _).add ((z.mute_tinDense _).smul _)).smul _)
  rail := by
    unfold Harp.Instrument.knock
    exact (Loss.stable _ _).box _ (fun _ => h.rail)
  recital := h.recital.knock a

variable (z r t) in
/-- A string-on target sharing rate (upper bound suffices)
and distance from the root. -/
structure Peg (F P X : z.Z.Pt) : Prop where
  pos : z.StringOn r t X
  rate : J X ≤ₐ[g] J P
  dist : dsq F X =ₐ[g] dsq F P

namespace Bale

variable {u v : Rod z.E} {f p b c : z.Bale}

theorem spark_bearing (n : z.Recital gS r t f.face) (h : z.Bearing r t u x) (i) :
    f.spark u i =ₐ[g] ℰ x f.face :=
  let ⟨_,e,s⟩ := h.points
  e ▸ n.points s (priced_basic _ _)

theorem crackles_bearing (n : z.Recital gS r t f.face) (h : z.Bearing r t u x) :
    f.Crackles u := by
  obtain ⟨_,_,s⟩ := h.points
  have m : gS.Mod (ℰ x f.face) := (n.costs_ax s.mod).mod
  intro i; trop -triggers only [m,spark_bearing n h i]

theorem bank_bearing (n : z.Recital gS r t p.face) (h : z.Bearing r t v y) :
    ∃ C : ℝˢ, 0 ≤ C ∧ gS.Mod C ∧
    ∀ {j}, Bid j → p.Bank v j (ℰ y p.face - C/j) := by
  obtain ⟨_,rfl,s⟩ := h.points
  obtain ⟨C,l,m,b⟩ := n.uniform_floor s.mod
  refine ⟨C,l,m,?_⟩
  intro j a w T t_
  have h : ℰ y p.face ≤ₐ[g]
      w.joule (oneRow z.E r _) T + j*D p w/2 + C/j :=
    b s t_.priced a w.face
  trop -triggers only [h]

theorem catch_bearing (n : z.Recital gS r t f.face) (a : TickSpan gS τ)
    (knock : p.face = z.harp.knock r t x τ f.face)
    (B : z.Peg r t f.face p.face b.face)
    (C : z.Peg r t f.face p.face c.face)
    (h : z.Bearing r t u x) :
    Catch f p b c u τ⁻¹ (ℰ x p.face) := by
  obtain ⟨v,rfl,s⟩ := h.points
  intro w z' d near T t_
  have d₁ : J w.face ≤ (J b.face + J c.face)/2 := by
    unfold Instrument.rateAt
    exact_mod_cast d _ (z.mute_rate _ _)
  have d₂ : J w.face ≤ₐ[g] J p.face := by trop -triggers only [d₁,B.rate,C.rate]
  have u_ : τ * ℰ x p.face + dsq f.face p.face/2 + dsq p.face w.face/2 ≤ₐ[g]
      τ * z'.joule (oneRow z.E r v) T + dsq f.face w.face/2 :=
    n.test_tick a s t_.priced knock near d₂ (f.len_mod w) (p.len_mod w)
  unfold D
  xtrop -triggers only [u_,B.dist,C.dist,a]

private theorem refund (n : z.Recital gS r t f.face) (a : TickSpan gS τ)
    (knock : p.face = z.harp.knock r t x τ f.face)
    (B : z.Peg r t f.face p.face b.face)
    (h : z.Bearing r t u x) :
    ℰ x p.face + τ⁻¹ * D p b/2 ≤ₐ[g] ℰ x b.face := by
  have d : Drinks b b b := by intro _ _; linarith
  have S : b.joule u (basicPick z.E (std false)) =ₐ[g] ℰ x b.face :=
    spark_bearing B.pos.recital h false
  xtrop -triggers only [catch_bearing n a knock B B h b b d
    (by rw [len_self]; trop) _ (basic_blue _ (std false)),S]

end Bale

open Bale

private theorem reprice {k a q A B U V W Z D H : ℝˢ}
    (m : Bid k) (b : gS.Mod a) (l : 0 ≤ a)
    (r : Bid q)
    (price :
      (k+k*a)*B + k*a*q*(A - k*a*(D+H)/2)
        ≤ₐ[g] k*W + k*a*Z/2)
    (u : A + k*D/2 ≤ₐ[g] U)
    (v : A + k*H/2 ≤ₐ[g] V) :
    (1+a)*B + a*q*(A-a*(U+V-2*A))
      ≤ₐ[g] W + a*Z/2 := by
  xtrop -triggers [k*a*q*a]

/-- Pricing two Pegs against a root and its knock. -/
theorem spin
    (n : z.StringOn r t F)
    (hx : gS.Mod (hvnorm x)) (hy : gS.Mod (hvnorm y))
    (tk : TickSpan gS τ)
    (knock : P = z.harp.knock r t x τ F) :
    ∃ C : ℝˢ, 0 ≤ C ∧ gS.Mod C ∧
    ∀ {a : ℝˢ}, 1 ≤ a → gS.Mod a →
    ∀ {j : ℕˢ}, 4*τ ≤ j → gS.Mod j →
    ∀ {X Y}, z.Peg r t F P X → z.Peg r t F P Y →
      (1+a)*(ℰ y P - C/j)
        + a*(j : ℝˢ)^2 * (ℰ x P - a*(ℰ x X + ℰ x Y - 2*ℰ x P))
        ≤ₐ[g] ℰ y F + a*(ℰ (y + (j:ℝˢ) • x) X + ℰ (y - (j:ℝˢ) • x) Y)/2 := by
  have o : z.StringOn r t P := knock ▸ n.knock x tk
  obtain ⟨f,rfl,fc⟩ := n.clean.bale n.rail
  obtain ⟨p,rfl,_⟩ := o.clean.bale o.rail
  obtain ⟨u,h⟩ := z.wind (r:=r) n.recital.clock hx
  obtain ⟨v,i⟩ := z.wind (r:=r) n.recital.clock hy
  obtain ⟨α,A⟩ := z.exists_pigment
  obtain ⟨C,C₁,C₂,bank⟩ := bank_bearing o.recital i
  refine ⟨_,C₁,C₂,?_⟩
  intro a a₁ a₂ j j₁ j₂ X Y B D
  obtain ⟨b,rfl,bc⟩ := B.pos.clean.bale B.pos.rail
  obtain ⟨d,rfl,dc⟩ := D.pos.clean.bale D.pos.rail
  have k_ : Bid τ⁻¹ := by trop -triggers only [tk]
  have l_ : Bid (τ⁻¹*a) := by trop -triggers only [k_,a₁,a₂]
  have j_ : Bid j := by trop -triggers only [tk,j₁,j₂]
  have m : (τ⁻¹+τ⁻¹*a)*j ≤ τ⁻¹*a*(j:ℝˢ)^2*τ⁻¹/2 := by
    have r : 4 ≤ τ⁻¹*j := by xtrop -triggers only [tk,j₁]
    xtrop -triggers only [k_,a₁,j_,r,τ⁻¹*a*j,τ⁻¹*j]
  have ju := h.nsmul j₂
  have fn := n.recital
  have bn := B.pos.recital
  have dn := D.pos.recital
  have bv := crackles_bearing bn i
  have price := due k_ l_ (catch_bearing fn tk knock B D h) bv
    (crackles_bearing dn i) m j_ (bank j_) A (rich A j_)
    ((stamp_center A fc (crackles_bearing fn h) (crackles_bearing fn i)).raise
      (spark_bearing fn i _).le)
    ((stamp_plus A j₂ bc (crackles_bearing bn h) (crackles_bearing bn ju)
      bv (crackles_bearing bn (i.add ju))).raise (spark_bearing bn (i.add ju) _).le)
    ((stamp_minus A j₂ dc (crackles_bearing dn h) (crackles_bearing dn ju)
      (crackles_bearing dn (i.sub ju))).raise (spark_bearing dn (i.sub ju) _).le)
  exact reprice k_ a₂ (by trop -triggers only [a₁])
    (by trop -triggers only [j_]) price (refund fn tk knock B h) (refund fn tk knock D h)

end Archive
end OAI.NumberTheory.RankCircuits
