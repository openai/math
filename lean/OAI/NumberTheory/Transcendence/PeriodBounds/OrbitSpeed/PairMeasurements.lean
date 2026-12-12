module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FrameChanges
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.ShearDirections

/-!
# The measured diamond

Symmetry and diagonal formulas; shear estimates; comparison.
As well as the stated diamond estimates we include the favorable speeds,
and control of the costs by favorable speed and elliptic energy.

Cf. also the earlier Schanuel sign estimates in a different setting.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open NormedSpace Filter SurfaceEnergy
open scoped Topology ENNReal Matrix.Norms.Frobenius Cabin

def mirror : Two := l 1 1 Complex.I

lemma cross_axis : l 1 1 1 = cross := by simp [cross,l_eq]

lemma cross_mirror : SemiconjBy cross mirror (-mirror) := by
  simp [SemiconjBy,neg_mul,cross,mirror,l_eq,two_mul]
  ext (_|_) (_|_) : 2 <;> simp [twoByTwo]

lemma err_skew (α γ : ℝ) (z : ℂ) :
    star (l α γ z - ((α+γ)/2) • l 1 1 z) = -(l α γ z - ((α+γ)/2) • l 1 1 z) := by
  ext (_|_) (_|_) : 2 <;> simp [Matrix.star_apply,l] <;> ring

def quarter := split Complex.I 1

lemma quarter_axis (α γ : ℝ) : SemiconjBy quarter (l α γ 1) (l α γ Complex.I) := by
  simp [SemiconjBy,quarter,split_eq,l_eq,two_mul,two_inj]
  rw [mul_comm _ (α:ℂ),mul_assoc (γ:ℂ), Complex.I_mul_I]
  simp

lemma quarter_ok : quarter.det ≠ 0 := vet_split Complex.I_ne_zero one_ne_zero

section

variable [Digit] {A : Arena} {t : Therm}
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι ℂ

variable {D D' : Dial (Matrix ι ι ℂ)} {B : Form (ComplexState A t ι)} {x y : ComplexState A t ι}

lemma Formula.read_exp (M : Formula general glCoord x B D) (a : F) :
    Tendsto (fun s : ℝ => sway x (exp (s • a)) ^ 2 / s ^ 2)
      (𝓝[≠] 0) (𝓝 (D.p a a)) :=
  M.velocity _ _ (by simp) (MExp.deriv_zero ℝ a) (.of_forall fun _ => vet_exp _)

lemma Formula.square_cap (M : Formula general glCoord x B D)
    {a : F} {C : ℝ} (h : OrbitDisplacementBound x a C) : D.p a a ≤ C^2 :=
  M.square_le (by simp) (MExp.deriv_zero ℝ a) (.of_forall fun _ => vet_exp _)
    (.of_le (.of_forall (fun s => (h s).trans (mul_comm _ _).le)) (fun _ => abs_nonneg _))

variable [Cabin] [A.FlagInterpolation] [A.Fold] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}]

lemma Formula.square_wire
    (Mx : Formula general glCoord x B D) (My : Formula general glCoord y B D')
    (hB : Appraisal B) {g : F} (hg : g.det ≠ 0) (e : x.wire g = y)
    {a a' : F} (ha : SemiconjBy g a a') :
    D'.p a' a' = D.p a a := by
  simpa [Dial.bill] using Mx.bill_wire My hB hg e ha (SemiconjBy.zero_right _)

end

section Nodes

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} [Cabin]

local notation "N" => ComplexState A t Unit

structure Gem (a b : N) (D : Dial Two) : Prop where
  edge : Edge a b
  reading : Formula general glCoord (pair a b) (StateSpace.tariff ..) D

variable {a b : ComplexState A t Unit} {D : Dial Two} {P : PairGauge}

lemma Edge.gem [A.Spry] (h : Edge a b) : ∃ D, Gem a b D :=
  (formulas.gl h.2.2 tariff).imp fun _ f => ⟨h,f⟩

lemma Edge.finite (h : Edge a b) : speed a ≠ ⊤ := by
  obtain ⟨C,c⟩ := h.2.2
  exact (pair_dial c).bound_ne_top

lemma dial_limit (h : speed a ≠ ⊤) :
    Tendsto (fun s => dist (a.dial s) a / |s|) (𝓝[≠] 0) (𝓝 (speed a).toReal) := by
  simpa [Function.comp_def, ENNReal.toReal_ofReal (div_nonneg dist_nonneg (abs_nonneg _))]
    using (ENNReal.tendsto_toReal h).comp (speed_limit a)

namespace Gem

lemma measure [A.Spry] (g : Gem a b D) (p : Matches P) (α γ : ℝ) :
    P.M a b α γ = D.bill (l α γ 1) (l α γ Complex.I) := by
  rw [match_M p g.edge tariff g.reading.bill]; rfl

lemma skew (g : Gem a a D) {v : Two} (k : star v = -v) : D.p v v = 0 :=
  le_antisymm ((g.reading.square_cap (equal_skew g.edge.1 k)).trans (by simp)) (D.nonneg v)

lemma line (g : Gem a a D) (sp : UnitaryActionLaws) :
    D.p cross cross = 2 * (speed a).toReal^2 := by
  have t := g.reading.read_exp cross
  apply tendsto_nhds_unique t
  have h := ((dial_limit g.edge.finite).pow 2).const_mul (2:ℝ)
  simp_rw [cross_square_move sp g.edge.1, mul_div_assoc]
  simpa [div_pow] using h

variable [A.Spry] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}]

lemma turn_right (g : Gem a b D) (α γ : ℝ) :
    D.p (l α γ Complex.I) (l α γ Complex.I) = D.p (l α γ 1) (l α γ 1) :=
  g.reading.square_wire g.reading tariff quarter_ok
    (phase_fix g.edge.1 g.edge.2.1 (by simp) (by simp)) (quarter_axis ..)

lemma cap (g : Gem a b D) (p : Matches P) {C α γ : ℝ}
    (h : OrbitDisplacementBound (pair a b) (l α γ 1) C) : P.M a b α γ ≤ 2 * C^2 := by
  rw [g.measure p]
  refine (D.bill_le ..).trans ?_
  rw [g.turn_right, _root_.two_mul]
  exact add_le_add (g.reading.square_cap h) (g.reading.square_cap h)

lemma round (g : Gem a a D) (sp : UnitaryActionLaws) :
    D.bill (l 1 1 1) (l 1 1 Complex.I) = 2 * (speed a).toReal^2 := by
  have e := g.reading.bill_wire g.reading tariff vet_cross (Tape.cross_pair a a)
    (show SemiconjBy cross cross cross from rfl) cross_mirror
  simp [Dial.bill,mirror, g.turn_right, cross_axis] at e
  rw [Dial.bill,g.turn_right,cross_axis]
  linarith only [e,g.line sp]

lemma diagonal (g : Gem a a D) (sp : UnitaryActionLaws) (p : Matches P) (α γ : ℝ) :
    P.M a a α γ = (α + γ)^2 * (speed a).toReal^2 / 2 := by
  rw [g.measure p, D.bill_congr (g.skew (err_skew α γ 1)) (g.skew (err_skew α γ Complex.I)),
    D.bill_scale,g.round sp]
  ring

end Gem

variable {x y : ComplexState A t Unit} {B : ℝ}

lemma self_edge (sp : UnitaryActionLaws) (ha : a.Maxwell) (hd : DilationSpeedBound a B) : Edge a a :=
  ⟨ha,ha,_,pair_self sp ha hd⟩

lemma normalized (ha : a.Maxwell) : down true a a = a ∧ up true a a = a :=
  ⟨StateSpace.RMaxwell.normalizedLow_self ha.real, StateSpace.RMaxwell.normalizedHigh_self ha.real⟩

lemma shear_undial (s : ℝ) (h : ShearBound (a.dial s) (b.dial s) B) :
    ShearBound a b B := by
  simpa [← StateSpace.dial_add,StateSpace.dial_zero] using shear_dial h (-s) (-s)

lemma favored [Speed] (sp : UnitaryActionLaws) (hx : x.Maxwell) (hy : y.Maxwell) (ha : a = x ∨ a = y)
    (hd : DilationSpeedBound a B) (m : Bool) :
    ShearBound (down m a a) (down m x y) (4 * B) ∧ ShearBound (up m x y) (up m a a) (4 * B) := by
  have ok : a.Maxwell := ha.elim (fun e => e ▸ hx) fun e => e ▸ hy
  have z : ShearBound (down true a a) (down true x y) (4 * B) ∧
      ShearBound (up true x y) (up true a a) (4 * B) := by
    rw [(normalized ok).1,(normalized ok).2,
      show 4 * B = loss true * (2 * B) by simp [loss]; ring]
    have s := shear_self_two sp ok hd
    have f := Speed.atA.shear_in hx hy ok true
    have g := Speed.atA.shear_out hx hy ok true
    rcases ha with rfl|rfl
    · exact ⟨f.left s,g.left s⟩
    · exact ⟨f.right s,g.right s⟩
  cases m
  · exact ⟨shear_undial _ z.1,shear_undial _ z.2⟩
  · exact z

variable [A.Spry] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] (p : Matches P)
include p

lemma gem_diagonal (sp : UnitaryActionLaws) (ha : a.Maxwell) (h : speed a ≠ ⊤) (α γ : ℝ) :
    P.M a a α γ = (α+γ)^2 * (speed a).toReal^2 / 2 := by
  obtain ⟨_,g⟩ := (self_edge sp ha (bound_speed h)).gem
  exact g.diagonal sp p α γ

lemma gem_X (h : Edge a b) (s : ShearBound a b B) : P.X a b ≤ 2 * B^2 := by
  obtain ⟨_,g⟩ := h.gem
  apply g.cap p
  rw [show l 1 0 1 = Matrix.single false true 1 by ext (_|_) (_|_) : 2 <;> simp [l]]
  simpa using (shear_thrust.mp s).2 1

lemma gem_shear (h : Edge a b) (s : ShearBound a b B) :
    P.X a b ≤ 2 * B^2 ∧ P.Y b a ≤ 2 * B^2 := by
  have k := domains.edge.rev h
  rw [PairGauge.Y, ← M_turn p k]
  exact ⟨gem_X p h s, gem_X p (domains.edge.turn k) (shear_conj s)⟩

section Sides

variable [Meter]

lemma priced (h : Edge a b) (s : ShearBound a b B ∨ ShearBound b a B) :
    P.X a b + P.Y a b ≤ 2 * P.H a b + 6 * B^2 := by
  have m := Meter.atA (A := A) (t := t) p
  rcases s with s|s
  · linarith only [gem_X p h s, m.psd h 2 1, m.quadratic h 2 1]
  · linarith only [(gem_shear p (domains.edge.rev h) s).2, m.psd h 1 2, m.quadratic h 1 2]

omit [Meter] in
lemma diagonal_le (sp : UnitaryActionLaws) (ha : a.Maxwell) (hd : DilationSpeedBound a B) : P.H a a ≤ 2 * B^2 := by
  rw [PairGauge.H, gem_diagonal p sp ha hd.bound_ne_top]
  linarith only [pow_le_pow_left₀ ENNReal.toReal_nonneg hd.speed_le 2]

private def Cheap (B : ℝ) (a b : N) := ShearBound a b (4*B) ∨ ShearBound b a (4*B)

private lemma carry [Laws] (m : Bool) {x' y' : N} (h : Edge a b) (h₁ : Edge x y) (h₂ : Edge x' y')
    (j : P.H x y + P.H x' y' ≤ P.H a b + 2 * B^2)
    (l : Cheap B (down m x x') (down m y y')) (u : Cheap B (up m x x') (up m y y')) :
    Controlled P a b B (down m x x') (down m y y') ∧
    Controlled P a b B (up m x x') (up m y y') := by
  have nn {x y : N} (g : Edge x y) := (Meter.atA p).nonneg (edge_arc g)
  have w {x y : N} (g : Edge x y) (c : Cheap B x y) (r : P.H x y ≤ P.H a b + 2 * B^2) :
      Controlled P a b B x y :=
    ⟨g,(priced p g c).trans (by linarith only [nn h, r, sq_nonneg B])⟩
  have k := ((Laws.atA p).compare (edge_arc h₁) (edge_arc h₂) m).trans j
  obtain ⟨hl,hu⟩ := domains.edge.compare h₁ h₂ m
  exact ⟨w hl l ((le_add_of_nonneg_right (nn hu)).trans k),
    w hu u ((le_add_of_nonneg_left (nn hl)).trans k)⟩

omit [A.FlagInterpolation] [A.Fold] [Cabin] [A.Spry] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] p [Meter] in
lemma order_ok (h : Edge a b) (e : Swaps a b x y) :
    x.Maxwell ∧ y.Maxwell ∧ (a = x ∨ a = y) ∧ (b = x ∨ b = y) := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.1,h.1⟩

lemma lead_here [Speed] [Laws] (sp : UnitaryActionLaws) : ShearDirectionBounds (A := A) (t := t) P where
  speed hx hy e _ := favored sp hx hy e
  cost h _ := priced p h
  left h e _ hd m := by
    obtain ⟨x,y,a,_⟩ := order_ok h e
    obtain ⟨l,u⟩ := favored sp x y a hd m
    have d := self_edge sp h.1 hd
    have i := diagonal_le p sp h.1 hd
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact carry p m h d h (by linarith only [i]) (.inl l) (.inr u)
    · exact carry p m h h d (by linarith only [i]) (.inl l) (.inr u)
  right h e _ hd m := by
    obtain ⟨x,y,_,b⟩ := order_ok h e
    obtain ⟨l,u⟩ := favored sp x y b hd m
    have d := self_edge sp h.2.1 hd
    have i := diagonal_le p sp h.2.1 hd
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact carry p m h h d (by linarith only [i]) (.inr l) (.inl u)
    · exact carry p m h d h (by linarith only [i]) (.inr l) (.inl u)

end Sides

section Square

variable [Lead]

lemma diamond (h : Edge a b) (e : Swaps a b x y) (hd : DilationSpeedBound a B) :
    Diamond P a b (down true x y) (up true x y) B := by
  obtain ⟨hx,hy,ha,_⟩ := order_ok h e
  obtain ⟨l,u⟩ := (Lead.atA p).speed hx hy ha hd true
  obtain ⟨f,g⟩ := (Lead.atA p).left h e hd true
  rw [(normalized h.1).1] at l f
  rw [(normalized h.1).2] at u g
  obtain ⟨j,j'⟩ := gem_shear p f.1 l
  obtain ⟨k',k⟩ := gem_shear p (domains.edge.rev g.1) u
  exact ⟨f.1,g.1,f.2,g.2, (add_le_add j' k').trans (by linarith only [sq_nonneg B]),
    l,u, j.trans (by linarith only [sq_nonneg B]), k.trans (by linarith only [sq_nonneg B])⟩

lemma diamond_other (h : Edge a b) (e : Swaps a b x y) (hd : DilationSpeedBound b B) :
    DualPairBounds P a b (down true x y) (up true x y) B := by
  obtain ⟨hx,hy,_,hb⟩ := order_ok h e
  obtain ⟨l,u⟩ := (Lead.atA p).speed hx hy hb hd true
  obtain ⟨f,g⟩ := (Lead.atA p).right h e hd true
  rw [(normalized h.2.1).1] at l f
  rw [(normalized h.2.1).2] at u g
  obtain ⟨j',j⟩ := gem_shear p (domains.edge.rev f.1) l
  obtain ⟨k,k'⟩ := gem_shear p g.1 u
  exact ⟨f.1,g.1,f.2,g.2,l,u, j.trans (by linarith only [sq_nonneg B]),
    k.trans (by linarith only [sq_nonneg B]),
    (add_le_add j' k').trans (by linarith only [sq_nonneg B])⟩

lemma gem_here (sp : UnitaryActionLaws) : PairOrderEstimates (A := A) (t := t) P where
  diagonal := gem_diagonal p sp
  shear h _ := gem_shear p h
  diamond h _ := diamond p h (.inr ⟨rfl,rfl⟩)
  diamond' h _ := diamond p h (.inl ⟨rfl,rfl⟩)
  other h _ := diamond_other p h (.inl ⟨rfl,rfl⟩)
  other' h _ := diamond_other p h (.inr ⟨rfl,rfl⟩)
  normalized_self := normalized
  diagonal_xy h := by
    rw [PairGauge.X, PairGauge.Y]
    simp [gem_diagonal p sp h.1 h.finite]

end Square
end Nodes

theorem Lead.of_prerequisites [Cabin] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] [Meter] [Laws] [Speed]
    (sp : UnitaryActionLaws) : Lead where
  atA p := lead_here p sp

theorem Diamonds.of_prerequisites [Cabin] [MeshCosts.CuspComparison.{1}] [MeshCosts.Scale.{1,1}] [Lead] (sp : UnitaryActionLaws) :
    Diamonds where
  atA p := gem_here p sp

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
