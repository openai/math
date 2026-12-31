module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Selected

/-!
# The frame inequality
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse UFrame

section

variable [Scope] [Clock]

private lemma fourth_part (x : ∀ [Tick], ℝ) (q : ℕ) :
    ink (x / (4*q)) = ink x / (4*q) := by
  rw [show ink (x / (4*q)) = ink ((4*(q : ℝ))⁻¹*x) by
        apply ink_congr; pulse; ring,
    ink_std_mul,std_inv,std_mul,std_ofNat,std_natCast]
  ring

private lemma ink_six (x : ∀ [Tick], ℝ) (q : ℕ) :
    ink (6*q*x) = 6*q*ink x := by
  rw [ink_std_mul (6*q),std_mul,std_ofNat,std_natCast]

private lemma tiny_cap {x : ∀ [Tick], ℝ} (h : Moderate base (glim x)) :
    ink (x / cap) = 0 := by
  rw [ink_eq_zero,glim_div,glim_cap,div_eq_mul_inv]
  exact h.mul_negligible ((negligible_inv rich.pos.ne').mpr between.not_moderate)

private lemma tiny_last {x : ∀ [Tick], ℝ} (h : Moderate base (glim x)) :
    ink (3*(x / (2*cap))) = 0 := by
  rw [show ink (3*(x / (2*cap))) = ink ((3/2)*(x/cap)) by
        apply ink_congr; pulse; rw [div_eq_mul_inv _ (2*_),mul_inv_rev]; ring,
    ink_std_mul (3/2), tiny_cap h,mul_zero]

end

section

variable [Scope] [Clock] {J : Type} [Fintype J] [Nonempty J]
    {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
    {s : Side}

namespace Session

variable [SessionKit]
    {C : ∀ [Tick], Climate L.S}
    {T : ∀ [Tick], Texture L D s J}
    {r : ∀ [Tick], Roster}
    {z : ∀ [Tick], L.F.board.Flag A}
    {P : ∀ [Tick], Palette D s J} {ε : HR}
    (h : Session C T r z P ε)

include h


private lemma upper (B : ∀ [Tick], Binding D s J P.panel) :
    (∑ j, ink (B.prize T L.F.board C cap z j)) +
      dot z (L.F.board.play (D.low C)) -
      copies (Nat.card J) s * (copies (Nat.card J) s * ink D.f - ink D.l) ≤ 0 := by
  rw [←neg_neg (copies (Nat.card J) s * ink D.f - ink D.l), ←h.tune.cold, mul_neg,sub_neg_eq_add]
  apply le_trans (le_add_of_nonneg_right h.rear_pos)
  have m : Moderate base (glim (dist z 0 ^ 2)) := by
    rw [glim_pow]; exact (tame_iff.mp h.steam.tame).pow 2
  conv_rhs => rw [←tiny_cap m]
  unfold dot
  rw [← ink_sum, ← ink_nat_mul, ← ink_add, ← ink_add, ← ink_add]
  apply ink_le
  pulse [h.gauge.climate] with hc
  exact B.sum_prize T L.F.board hc (zero_lt_one.trans_le cap_ge) z

variable [ProjectionBound] [EN.PredictionResults]
  {d : ∀ [Tick], Draw T r P}

private lemma pane (m : Draw.Selected C T r z P d) (j : J) :
    dot (d.image j z) ((d.slot j).play (d.tag C j)) ≤
      ink (d.plan.prize T L.F.board C cap z j) +
      (dot z z + ink D.l + 2*dot z (L.F.board.play (D.low C)) -
        copies (Nat.card J) s ^ 2 * (ink D.f : HR)) / (4*Nat.card J) +
      6*Nat.card J*ε := by
  let a := copies (Nat.card J) s
  let q := Nat.card J
  let X : ∀ [Tick], Screen L.S := d.slot j
  let y : ∀ [Tick], X.Flag A := d.image j z
  let l : ∀ [Tick], Port A (A.prod P.panel.rear) := .left ..
  let test : ∀ [Tick], X.Flag A := X.play (d.tag C j)
  let loss : ∀ [Tick], ℝ :=
    dist (y + X.play (D.low C)) ((X.play (D.full C)).scale a) ^ 2
  have wave : Often (∃ u : L.S.Flag (A.prod P.panel.rear), Gust D C s P.panel.rear u ∧
      pairing y test + pairing (X.run l y) (X.play u) ≤
        d.plan.prize T X C cap y j + loss/(4*q) + 6*q*(D.amp^2 * P.error) +
        3*(dist y 0 ^ 2/(2*cap))) := by
    pulse [m.good,h.cal,h.gauge.climate,h.gauge.drum.amp] with g c hc ha
    exact d.plan.reactive T X hc ha (g.rank j) cap_ge y (c d.row).1 (g.code j)
  have rank : Often (X.rank = 1) := by pulse [m.good] with g; exact g.rank j
  have yp := SessionKit.reduce (A := A) h.works (X := d.shape j) rank
  have yn : dot y y = dot z z := yp.self z
  have ly : dot y (X.play (D.low C)) = dot z (L.F.board.play (D.low C)) := m.root j
  have price : InTune D C y (a*ink D.f - ink D.l) :=
    h.tune.preserve h.gauge.opp rank yp
  have l_eq : ink loss = dot z z + ink D.l + 2*dot z (L.F.board.play (D.low C)) -
      (a:HR)^2*ink D.f := by
    change gap2 _ _ = _
    rw [gap2_eq, dot_plus, yn, ly, h.gauge.root_power rank,
      dot_nat_right,dot_nat_left,dot_nat_right,
      (price.plus (h.gauge.root rank)).full, dot_play rank,h.gauge.full]
    ring
  obtain ⟨u,hu⟩ := wave.choose
  have gust : 0 ≤ dot (X.run l y) (X.play u) := by
    have le := (SessionKit.reduce h.works (X := d.shape j) rank).le (L.F.board.run l z) (L.F.board.play u)
    simp only [Beam.flag_run,Beam.flag_play] at le
    exact (h.gust_pos (by pulse [hu] with g; exact g.1)).trans le
  have peak : dot y test + dot (X.run l y) (X.play u) ≤ ink (d.plan.prize T X C cap y j +
      loss/(4*q) + 6*q*(D.amp^2 * P.error) + 3*(dist y 0 ^ 2/(2*cap))) := by
    unfold dot
    rw [←ink_add]
    apply ink_le
    pulse [hu] with g
    exact g.2
  rw [ink_add,ink_add,ink_add,fourth_part,l_eq,ink_six,
    tiny_last (by rw [glim_pow]; exact (tame_iff.mp price.along.tame).pow 2),add_zero] at peak
  apply le_trans ((le_add_of_nonneg_right gust).trans peak)
  rw [← m.sheet j]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.cost (by positivity))

variable [SortInput]

lemma profile :
    ProfileBound D C (copies (Nat.card J) s) z (12*(Nat.card J : HR)^2*ε) := by
  refine ⟨h.steam.tame, h.tune.full, by rw [h.tune.cold, neg_sub], ?_⟩
  obtain ⟨d,m⟩ := h.select
  let q := Nat.card J
  let a := copies q s
  let loss : HR := dot z z + ink D.l + 2*dot z (L.F.board.play (D.low C)) - (a:HR)^2*ink D.f
  have bound : dot z z ≤ ∑ j : J, (ink (d.plan.prize T L.F.board C cap z j) +
      loss/(4*q) + 6*q*ε) := by
    refine m.value.trans ?_
    unfold Draw.value
    rw [ink_sum]
    exact Finset.sum_le_sum fun j _ => h.pane m j
  have nq : (0:HR) < q := Nat.cast_pos.mpr Nat.card_pos
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    show (q:HR)*(loss/(4*q)) = loss/4 by field_simp] at bound
  rw [←dot_self,←dot_self,dot_plus,h.gauge.root_power h.rank,
    h.tune.center_dot (h.gauge.root h.rank)]
  unfold Drum.center
  rw [h.tune.along.symm.dot_shifts h.tune.along.symm,h.tune.cold,h.gauge.cold_power h.rank]
  unfold loss at bound
  linear_combination 2*bound + 2*h.upper d.plan

end Session

end

theorem frameProof [EN.PredictionResults] [ProjectionBound] [SortInput] [SessionKit] :
    FrameAPI where
  frame := by
    intro _ _ _ _ _ _ _ _ hw h _ hc _ _ _ g _ hz _ cal
    obtain ⟨size,_,cal,cost,rear,small⟩ := cal
    exact Session.profile ⟨⟨hw,hc⟩, h, g, hz, size, cal, cost, rear, small⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
