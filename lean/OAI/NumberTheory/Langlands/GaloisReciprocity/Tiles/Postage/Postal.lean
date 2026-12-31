module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stops.Placements
public import OAI.ArithmeticGeometry.Langlands.Pack.Transfer
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.OnRoad
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Qualitative transfer over the source band

When the clock is slow enough for zero error bounds in ink.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse Real

variable [Scope] [Clock]

/-- Stops and prime band. -/
structure Postage (L : ∀ [Tick], Mill) (o : ∀ [Tick], Stops) (T : ∀ [Tick], ℝ)
    (E : ∀ [Tick], Finset Nat.Primes) : Prop where
  loaded : Stops.Loaded o
  large : Often (200 ≤ T)
  growth : Often (o.P^5 ≤ exp (T/8))
  threshold : Often (L.threshold ≤ T/8)
  good : Often (∀ k ∈ Pack.source T, L.K.good k)
  small : Negligible base (glim (Pack.mass E / T / o.w))

variable {L : ∀ [Tick], Mill} {o : ∀ [Tick], Stops}
  {T z : ∀ [Tick], ℝ} {E : ∀ [Tick], Finset Nat.Primes}

namespace Postage

private def localSet (E : Finset Nat.Primes) (g : ℝ) := E ∩ Pack.band (g-2) (g+2)

section
omit [Scope] [Clock]

private theorem in_band {k : Nat.Primes} {g : ℝ} (hz : zone g k) :
    k ∈ Pack.band (g-2) (g+2) := by
  rw [Pack.mem_band]
  change log k.val ∈ Set.Icc _ _
  constructor <;> linarith only [abs_le.mp hz]

private theorem source {k : Nat.Primes} {T g : ℝ} {E : Finset Nat.Primes}
    (hz : zone g k) (hr : OnRoad T E g) : k ∈ Pack.source T := by
  have m := Pack.mem_band.mp (in_band hz)
  exact Pack.mem_band.mpr ⟨le_trans (by linarith only [hr.1]) m.1,
    le_trans m.2 (by linarith only [hr.2.1])⟩

private theorem pos (E : Finset Nat.Primes) : 0 ≤ Pack.mass E :=
  Finset.sum_nonneg fun p _ => div_nonneg
    (log_nonneg (by exact_mod_cast p.property.one_lt.le)) (Nat.cast_nonneg _)

end

theorem route (h : Postage L o T E) {b c : ∀ [Tick], Band} {s : Side}
    (hw : Often (b.w = o.w)) (hr : Often (OnRoad T E (Band.gap s b c)))
    (hl : Often (o.P^5 ≤ exp (Band.gap s b c)) →
      Negligible fuel (glim (b.other s / c.m)) ∧ Negligible fuel (glim (c.other s.flip / b.m)))
    {P : (∀ [Tick], Nat.Primes) → Prop}
    (hp : ∀ k : ∀ [Tick], Nat.Primes, Often (k ∈ Pack.source T \ E) → P k) : Route L s b c P := by
  obtain ⟨l,r⟩ := hl (by
    pulse [hr,h.growth] with hg ht
    exact ht.trans (exp_le_exp.mpr (by linarith only [hg.1])))
  refine ⟨⟨l,r,?_,?_⟩, fun [Tick] => localSet E (Band.gap s b c), ?_, ?_⟩
  · pulse [hr,h.threshold] with hg ht; linarith only [hg.1,ht]
  · pulse [hr,h.good] with hg ht; exact fun k hz => ht k (source hz hg)
  · refine ((limited_std 4000).moderate.mul_negligible h.small).mono (leO_of_abs_le ?_)
    pulse [hr,hw,h.loaded.valid] with hg hw ho
    change |Pack.mass (localSet E (Band.gap s b c)) / b.w| ≤ _
    rw [hw, abs_of_nonneg (div_nonneg (pos _) ho.wp.le)]
    refine le_trans ?_ (le_abs_self _)
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hg.2.2 ho.wp.le
  · intro k hz hk
    apply hp
    pulse [hr,hz,hk] with hg hz hk
    exact Finset.mem_sdiff.mpr ⟨source hz hg, fun e =>
      hk (Finset.mem_inter.mpr ⟨e,in_band hz⟩)⟩

variable {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
  {C : ∀ [Tick], Climate L.S}
  {J : Type} [Fintype J] [Nonempty J]

/-- Four auxiliary comparisons at low time `a` and high time `b`. -/
def Tracking (C : ∀ [Tick], Climate L.S) (J : Type) [Fintype J] [Nonempty J]
    (T : ∀ [Tick], ℝ) (E : ∀ [Tick], Finset Nat.Primes)
    (x : ∀ [Tick], Stroke L D .low (o.left z))
    (y : ∀ [Tick], Stroke L D .high o.right)
    (a b : ∀ [Tick], ℝ) : Prop :=
  ∃ (R : ∀ [Tick], Reel L D .low J) (S U : ∀ [Tick], Reel L D .high J),
    (∀ [Tick], R.band = o.low a) ∧
    (∀ [Tick], S.band = o.high b) ∧
    (∀ [Tick], U.band = o.shim) ∧
    Reel.Framed C R 0 ∧ Reel.Framed C S 0 ∧ Reel.Framed C U 0 ∧
    ∀ k : ∀ [Tick], Nat.Primes, Often (k ∈ Pack.source T \ E) →
    ((∀ (i j : ∀ [Tick], Row) (u v : ∀ [Tick], J),
        Edge C (R.stroke i u) (S.stroke j v) (.refl A) (.refl A) k 0) ∧
     (∀ (i j : ∀ [Tick], Row) (u v : ∀ [Tick], J),
        Edge C (R.stroke i u) (U.stroke j v) (.refl A) (.refl A) k 0) ∧
     (∀ (i : ∀ [Tick], Row) (u : ∀ [Tick], J),
        Edge C (R.stroke i u) y (.refl A) (.refl A) k 0) ∧
     (∀ (i : ∀ [Tick], Row) (u : ∀ [Tick], J),
        Edge C x (S.stroke i u) (.refl A) (.refl A) k 0))

variable [CornerAPI]

open UFrame

theorem fourth_zero (h : Often L.Works) (hc : Often C.Valid) (hd : Drum.Good D)
    {R : ∀ [Tick], Reel L D .low J} {S U : ∀ [Tick], Reel L D .high J}
    (hr : Reel.Framed C R 0) (hs : Reel.Framed C S 0) (hu : Reel.Framed C U 0)
    {b c : ∀ [Tick], Band} {d : ∀ [Tick], Shot} (hb : Seatback C U b c d)
    {x : ∀ [Tick], Stroke L D .low b} {y : ∀ [Tick], Stroke L D .high c}
    (hx : Stroke.Lit C x) (hk : Often x.Kept) (hy : Stroke.Lit C y)
    (cr : Reel.Cross C R S (.refl A) (.refl A) 0)
    (cu : Reel.Cross C R U (.refl A) (.refl A) 0)
    (up : Reel.Up C R y 0) (down : Reel.Down C S x 0) :
    ink y.level ≤ ink (hit d (x.flag C) (y.flag C)) := by
  have gs := CornerAPI.align h hc hd le_rfl hr hs cr
  have gu := CornerAPI.align h hc hd le_rfl hr hu cu
  simp only [mul_zero, add_zero] at gs gu
  have gs0 := hazy_gap2.mpr (le_antisymm gs.gap_sq (gap2_nonneg ..))
  have gu0 := le_antisymm gu.gap_sq (gap2_nonneg ..)
  have su := hazy_gap2.mp (gs0.symm.trans (hazy_gap2.mpr gu0))
  have cold := le_antisymm gu.right (gap2_nonneg ..)
  obtain ⟨δ,hδ,e⟩ := CornerAPI.fourth h hc hd hr hs hu hb hx hk hy le_rfl up down
    (moderate_ink.mpr hd.size) negligible_zero
    (by rw [gu0]; exact negligible_zero) (by rw [su]; exact negligible_zero)
    (by rw [cold]; exact negligible_zero)
  simpa [ink,trim_trim,trim_eq_zero.mpr hδ] using trim_mono base e

theorem deliver (h : Often L.Works) (hc : Often C.Valid) (hd : Drum.Good D)
    (post : Postage L o T E)
    (lo : Often (0 ≤ z)) (hi : Often (z ≤ T)) {d : ∀ [Tick], Shot}
    (hs : Often (d.start = .low)) (v : Often (d.Valid L.K))
    (m : Often ((L.K.frob d.p)^d.j ∈ L.D.H)) (e : Often (z = delay d))
    {x : ∀ [Tick], Stroke L D .low (o.left z)}
    {y : ∀ [Tick], Stroke L D .high o.right}
    (hx : Stroke.Lit C x) (hk : Often x.Kept) (hy : Stroke.Lit C y)
    (track : ∀ (a b : ∀ [Tick], ℝ), Often (|a| ≤ T) → Often (|b| ≤ T) →
      Tracking C J T E x y a b) :
    ink y.level ≤ ink (hit d (x.flag C) (y.flag C)) := by
  have : Often (∃ a b, OnRoad T E (b-a) ∧ OnRoad T E (1-a) ∧
      OnRoad T E (0-a) ∧ OnRoad T E (b- -z)) := by
    pulse [post.large,lo,hi] with ht ha hb
    exact exists_onRoad E ht ha hb
  obtain ⟨a,p⟩ := this.choose
  obtain ⟨b,q⟩ := p.choose
  have ha : Often (|a| ≤ T) := by
    pulse [q] with g
    exact abs_le.mpr (by constructor <;> linarith only [g.2.2.1.1,g.2.2.1.2.1])
  have hb : Often (|b| ≤ T) := by
    pulse [q,lo,hi] with g l h
    exact abs_le.mpr (by constructor <;> linarith only [g.2.2.2.1,g.2.2.2.2.1,l,h])
  obtain ⟨R,S,U,r,s,u,hr,hS,hu,test⟩ := track a b ha hb
  refine fourth_zero h hc hd hr hS hu (post.loaded.seatback C (by pulse; exact u)
    lo hs v m e) hx hk hy ?_ ?_ ?_ ?_
  · refine post.route ?_ ?_ ?_ (fun k hk => (test k hk).1)
    · pulse; rw [r]; rfl
    · pulse [q] with g; rw [r,s]; exact g.1
    · simp only [r,s]
      intro hgap
      have re := post.loaded.across (a:=a) (b:=b) hgap
      exact ⟨re.left,re.right⟩
  · refine post.route ?_ ?_ ?_ (fun k hk => (test k hk).2.1)
    · pulse; rw [r]; rfl
    · pulse [q] with g; rw [r,u]; exact g.2.1
    · simp only [r,u]
      intro hgap
      have re := post.loaded.behind (a:=a) hgap
      exact ⟨re.left,re.right⟩
  · refine post.route ?_ ?_ ?_ (fun k hk => (test k hk).2.2.1)
    · pulse; rw [r]; rfl
    · pulse [q] with g; rw [r]; exact g.2.2.1
    · simp only [r]
      intro hgap
      have re := post.loaded.ahead (a:=a) hgap
      exact ⟨re.left,re.right⟩
  · refine post.route ?_ ?_ ?_ (fun k hk => (test k hk).2.2.2)
    · pulse; rw [s]; rfl
    · pulse [q] with g; rw [s]; exact g.2.2.2
    · simp only [s]
      intro hgap
      have re := post.loaded.back (b:=b) (z:=z) hgap
      exact ⟨re.right,re.left⟩

end Postage

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
