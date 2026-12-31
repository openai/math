module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Relay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# A fleet of nearly complete ferries

If a single lane doesn't pay for the trip but a fleet does,
we can pick one for relaying and billing a given test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

abbrev ferryboat (b c : Band) (p : Nat.Primes) : Lane := ⟨.low,b,.high,c,shot .low p⟩

/-- Total nominal area. -/
def tonnage (L : Mill) (b c : Band) (P : Finset Nat.Primes) :=
  ∑ p : P, (ferryboat b c p).den L

variable [Scope] [Clock]
  {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}

structure Fleet (r : ∀ [Tick], Recipe L A) (b c : ∀ [Tick], Band)
    (P : ∀ [Tick], Finset Nat.Primes) : Prop where
  many : Often P.Nonempty
  ferry (p : ∀ [Tick], Nat.Primes) (hp : Often (p ∈ P)) : Ferry L (ferryboat b c p)
  shots : Often (Shot.Spray (spray .low P) L.K)
  side : (fun [Tick] => r.side) = (fun [Tick] => .low)
  apart : Often (∃ i : r.row, ∀ j, j ≠ i → Disjoint (r.band j).times b.times)
  apart' : Often (∀ i, Disjoint (r.band i).times c.times)
  tank : Negligible fuel (glim (r.tank b / tonnage L b c P))

namespace Fleet

section
omit [Scope] [Clock]

private lemma pick {ι : Type} [Fintype ι] [Nonempty ι] (den a f : ι → ℝ) (B : ℝ)
    (hd : ∀ i, 0 < den i) (b : ∑ i, a i * f i ≤ B) :
    ∃ i, a i / den i * f i ≤ B / ∑ i, den i := by
  have p : 0 < ∑ i, den i := Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
  by_contra! h
  have h' (i) : B / ∑ j, den j < a i * f i / den i := by rw [mul_div_right_comm]; exact h i
  have q := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    (lt_div_iff₀ (hd i)).mp (h' i)
  rw [← Finset.mul_sum, div_mul_cancel₀ _ p.ne'] at q
  exact q.not_ge b

end

variable {r : ∀ [Tick], Recipe L A} {b c : ∀ [Tick], Band}
  {P : ∀ [Tick], Finset Nat.Primes}

/-- Error along a lane, for a capped test and modified response. -/
private def bill {L : Mill} {A : Alphabet} (u : Lane) (y : L.F.board.Flag A)
    (x : (L.slot u.s u.b).Flag A) :=
  dist ((u.left L).flag ((L.atBand u.s u.b).flag y)) ((u.right L).flag ((L.atBand u.t u.c).flag y)) ^ 2 +
  (u.left L).rebate ((L.atBand u.s u.b).flag y) x

variable {z : ∀ [Tick], L.F.board.Flag A} {x : ∀ [Tick], (L.slot .low b).Flag A}

private lemma choose (h : Fleet r b c P)
    (a : Recipe.Ready r) (hz : Steam r z) (hx : Cheap x) :
    ∃ (y : ∀ [Tick], L.F.board.Flag A) (x' : ∀ [Tick], (L.slot .low b).Flag A)
      (p : ∀ [Tick], Nat.Primes),
      Hazy z y ∧ Hazy x x' ∧ Fits y ∧ Fits x' ∧ Often (p ∈ P) ∧
      ink ((ferryboat b c p).area L / (ferryboat b c p).den L *
        bill (ferryboat b c p) y x') ≤ 0 := by
  obtain ⟨_,hq⟩ := Often.choose h.many
  have g := h.ferry _ hq
  obtain ⟨y,e,f,⟨t,mt,cy⟩,m⟩ := hz.station h.side g.b g.c h.apart h.apart'
    (spray .low P) h.shots
  obtain ⟨x',ex,fx,t',mt',cx⟩ := hx.serves.up credit.subpower.moderate
  let d : ∀ [Tick], ℝ :=
    friction (b.shape L.D .low) (c.shape L.D .high) (spray .low P) y / r.tank b +
      2*cap*(t + |t'|)
  have md : Moderate fuel (glim d) := by
    simp only [d,glim_add,glim_mul,glim_cap,glim_abs]
    exact m.add (((limited_std 2).moderate.mul credit.subpower.moderate).mul (mt.add mt'.abs))
  have ok : Often (∃ p ∈ P, (ferryboat b c p).area L / (ferryboat b c p).den L *
        bill (ferryboat b c p) y x' ≤ d * (r.tank b / tonnage L b c P)) := by
    have ft := fits_flag f (L.atBand .low b)
    unfold Fits at ft fx
    pulse [ft,fx,cy,cx,g.works,h.shots,h.many,g.b.reg,tank_volume a g.b h.side,
      g.b.good,g.c.good] with f fx cy cx w s n reg v i j
    have : Nonempty (P : Type) := n.to_subtype
    have pc := zero_le_one.trans cap_ge
    have pp : 0 ≤ (↑(2*cap:ℝ) : EReal) := EReal.coe_nonneg.mpr (by positivity)
    have star : Shot.Star (spray .low P) (b.shape L.D .low) (fun _ => c.shape L.D .high) :=
      ⟨fun p => ⟨s.valid p,i.short ..,j.short ..⟩,s.inj⟩
    have rb := Fee.Charges.rebate_le (w.sound.charges_left _ _ _ star reg) pc pc f fx
    have rb' := rb.trans (add_le_add (mul_le_mul_of_nonneg_left cy pp)
      (mul_le_mul_of_nonneg_left cx pp))
    rw [← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,EReal.coe_le_coe_iff] at rb'
    refine (pick (fun p : P => (ferryboat b c p).den L)
      (fun p => (ferryboat b c p).area L)
      (fun p => bill (ferryboat b c p) y x') (d * r.tank b)
      (fun p => Lane.den_pos (u := ferryboat b c p) i j _) ?_).elim fun p hp =>
      ⟨_,p.property,by rw [← mul_div_assoc]; exact hp⟩
    simp only [bill,d,mul_add,Finset.sum_add_distrib]
    rw [add_mul,div_mul_cancel₀ _ ((i.vol_pos .low).trans_le v).ne']
    refine add_le_add le_rfl (rb'.trans ?_)
    rw [add_mul,mul_assoc (2*cap) t,mul_assoc (2*cap) |t'|]
    have := i.vol_pos .low
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul (le_abs_self _) v this.le (abs_nonneg _)
  obtain ⟨p,v⟩ := Often.choose ok
  refine ⟨y,x',p,e,ex,f,fx,by pulse [v] with r; exact r.1,?_⟩
  have zero : ink (d * (r.tank b / tonnage L b c P)) = 0 := by
    rw [ink_eq_zero,glim_mul]
    exact (credit.subpower.moderate.trans between.subpower.moderate).of_negligible
      (md.mul_negligible h.tank)
  refine le_trans (ink_le ?_) zero.le
  pulse [v] with r; exact r.2

/-- A shot that relays and captures a given left test. -/
theorem pilot (h : Fleet r b c P)
    (a : Recipe.Ready r) (hz : Steam r z) (hx : Cheap x) :
    ∃ p : ∀ [Tick], Nat.Primes, Often (p ∈ P) ∧
      Hazy (((ferryboat b c p).left L).flag ((L.atBand .low b).flag z))
        (((ferryboat b c p).right L).flag ((L.atBand .high c).flag z)) ∧
      dot (((ferryboat b c p).left L).flag ((L.atBand .low b).flag z)) (((ferryboat b c p).left L).flag x)
        = dot ((L.atBand .low b).flag z) x := by
  obtain ⟨y,x',p,e,ex,f,fx,hp,v⟩ := h.choose a hz hx
  let u : ∀ [Tick], Lane := ferryboat b c p
  have g : Ferry L u := h.ferry _ hp
  have w := g.passLeft.unit_ink
  have mw : Moderate base (glim (u.area L/u.den L)) := moderate_ink.mp (by rw [w]; exact moderate_one)
  have my := e.symm.tame hz.tame
  have m : Moderate base (gap ((u.left L).flag ((L.atBand u.s u.b).flag y))
      ((u.right L).flag ((L.atBand u.t u.c).flag y))) :=
    (g.passLeft.tame ((g.b.preserve g.works).tame my)).mgap
      (g.passRight.tame ((g.c.preserve g.works).tame my))
  let rebate : ∀ [Tick], ℝ :=
    u.area L / u.den L * (u.left L).rebate ((L.atBand .low b).flag y) x'
  have nn : 0 ≤ ink rebate := by
    apply ink_nonneg
    pulse [g.passLeft.bal] with a
    exact mul_nonneg (a.nonneg ()) (Beam.rebate_nonneg ..)
  have q : gap2 ((u.left L).flag ((L.atBand u.s u.b).flag y))
      ((u.right L).flag ((L.atBand u.t u.c).flag y)) + ink rebate ≤ 0 := by
    have m' := (moderate_gap ..).mp m
    rw [gap2] at m' ⊢
    rw [← one_mul (ink _),← w, ← ink_mul mw (moderate_ink.mp m')]
    simp only [bill,mul_add,ink_add] at v
    exact v
  have nn' := gap2_nonneg ((u.left L).flag ((L.atBand u.s u.b).flag y))
      ((u.right L).flag ((L.atBand u.t u.c).flag y))
  have g' := (g.b.preserve g.works).hazy e
  refine ⟨p,hp, (g.passLeft.hazy g').trans (Hazy.trans (hazy_gap2.mpr ?_)
    (g.passRight.hazy ((g.c.preserve g.works).hazy e)).symm),?_⟩
  · exact le_antisymm ((le_add_of_nonneg_right nn).trans q) nn'
  · have r0 : ink rebate = 0 := le_antisymm ((le_add_of_nonneg_left nn').trans q) nn
    exact (g.passLeft.lift ((g.b.preserve g.works).tame hz.tame) hx.tame
      g' ex (fits_flag f _) fx).trans ((congrArg (_+·) r0).trans (add_zero _))

/-- Slot pairings against restriction of a response, across
a step addition. -/
theorem capture (h : Fleet r b c P)
    (a : Recipe.Ready r) (hz : Steam r z)
    {x' : ∀ [Tick], (L.slot .low b).Flag A} {y : ∀ [Tick], (L.slot .high c).Flag A}
    (hx : Cheap x) (hx' : Cheap x') (hy : Cheap y)
    (step : ∀ p : ∀ [Tick], Nat.Primes, Often (p ∈ P) →
      Hazy (((ferryboat b c p).left L).flag x')
        ((((ferryboat b c p).left L).flag x) + (((ferryboat b c p).right L).flag y))) :
    dot x ((L.atBand .low b).flag z) + dot ((L.atBand .high c).flag z) y ≤
      dot x' ((L.atBand .low b).flag z) := by
  obtain ⟨p,hp,gap,pay⟩ := h.pilot a hz hx'
  have g := h.ferry _ hp
  have bz := (g.b.preserve g.works).tame hz.tame
  have cz := (g.c.preserve g.works).tame hz.tame
  have e := g.passLeft.lift_le (cheap_boxed hx) (.of_fits bz (fits_flag hz.fits _))
  have f := g.passRight.lift_le (.of_fits cz (fits_flag hz.fits _)) (cheap_boxed hy)
  conv_rhs => rw [dot_comm,← pay,dot_comm, (step p hp).gsubst_dot (g.passLeft.tame bz)]
  refine le_trans (add_le_add e (f.trans ?_)) (dot_super ..)
  rw [← gap.gsubst_dot (g.passRight.tame hy.tame),dot_comm]

end Fleet
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
