module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.WinterClub.Winter
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Boil

/-!
# The Winter Club results

`Camp.spikes` from `Alpine`, and `Camp.bin` from `Week`.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.WinterClub

open Pair Party Rink Warm Filter
open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
  {x : Hall.{u} S} {y : Hall.{v} S} {xb : Hall S} {yp : Hall S}
  {τ : Type} [Finite τ] {d : τ → ℕ} {p : Panel d} {b : Budget}
  {W : Type} [AddCommGroup W] [Module ℝ W]
  (g : Game x y M ι) (D : Course W (Box p b)) (c : Collar W)
  (bare : Deal y xb M) (plus : Deal yp xb M)
  (wx : xb.ix → W) (wy : y.ix → W)
  (pos : xb.ix → ℝ → ι → ℂ)
variable
  (XP : Ramp xb x) (YP : Ramp y yp)
  (Ω : M) (area : M → ℝ)
  (value n : ℝ)

variable {g D c bare plus wx wy pos XP YP Ω area value n}
  (C : Camp g D bare wx wy pos XP area)

namespace Camp

open CategoryTheory.Langlands

include C

section

variable {i : xb.ix} {z : ℝ} {k l : x.ix} {a : Mor (x.wire l) (xb.wire i)}
  {s : Mor (x.wire k) (x.wire l)}

omit [Finite ι] [Finite τ] [Module ℝ W] in
theorem pays (ha : XP i 0 l a) (hs : XP i z k (s ≫ₐ a)) (m : Mosaic y p) :
    Paid g (pos i z) m s where
  paid := C.euler hs
  earlier Z := by rw [C.step hs]; exact C.euler ha Z
  kernel j ω := by rw [← C.pull ha, ← Mor.seq_pull, ← wl_seq, C.pull hs]

omit [Finite ι] [Finite τ] [Module ℝ W] in
theorem zero_mass (ha : XP i 0 l a) (hi : a.IsIso) (j ω) :
    g.d.mass j l ω = area ω * D.B (wx i + wy j) := by
  rw [← C.mass, mass_eq_cost C.game_good, mass_eq_cost C.bare_good]
  refine send_cost _ (C.pull ha j) ?_
  rw [Mor.push_top]
  exact Mor.epic_iff_range.mp ((tLeft _).map_isIso hi).epic

public theorem spikes [TensorMeasured S] [PartyAPI.{u,v}]
    (h : Alpine g D wy pos XP) (Ω : M) :
    Spikes g.batch D Ω (area Ω) := by
  intro p hp
  obtain ⟨u,hu⟩ := h.rays p hp
  refine ⟨u, hu.mono ?_⟩
  rintro t ⟨i,k,e,he,hs⟩
  refine ⟨wx i, h.passes.mono ?_⟩
  rintro n ⟨m,hm⟩
  obtain ⟨l,a,ha,hi⟩ := C.yaw i
  let s := e ≫ₐ hi.iso.inv
  have pay : Paid g (pos i (p g.i)) m s := C.pays ha (by
    change XP i _ _ ((e ≫ₐ hi.iso.inv) ≫ₐ hi.iso.hom)
    rwa [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]) _
  rw [hs] at pay
  refine PartyAPI.spike (g := g) (m := m) (f := s) ?_ C.unit
  exact ⟨hm.ticket, pay, fun _ => by rw [C.zero_mass ha hi, hm.width],
    fun _ => by rw [C.paid he, hm.width]⟩

end

variable {σ : Type} {dv : σ → ℕ} {q : Panel dv}
  {mx : Mosaic xb q} {t : q.Test}

structure Climbs (XP : Ramp xb x) (pos : xb.ix → ℝ → ι → ℂ) (z : ℝ)
    (r : Runner x ι mx t) : Prop where
  yaw (k i) : XP _ 0 _ (r.mount k i).inv
  pay (k i) : XP _ z _ (r.step k i ≫ₐ (r.mount (k+1) i).inv)
  agree (k) (i : t.Layer (k+1)) : r.pos k = pos (mx.tile (t.pt i)) z

omit [Finite τ] [Finite ι] in
theorem climb (t₀ : Trek D c wx pos XP n mx t) :
    ∃ r : Runner x ι mx t, Climbs XP pos (n + c.shift) r := by
  choose plain a ha hi using fun k (i : t.Layer k) => C.yaw (mx.tile (t.pt i))
  choose paid e he using t₀.pay
  have flat (k) : ∃ p, ∀ i : t.Layer (k+1), p = pos (mx.tile (t.pt i)) (n + c.shift) := by
    rcases isEmpty_or_nonempty (t.Layer (k+1)) with _ | ⟨⟨i⟩⟩
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨_, t₀.flat k i⟩
  choose p hp using flat
  refine ⟨⟨plain, fun k i => (hi k i).iso.symm, p, paid, fun k i =>
    e k i ≫ₐ (hi _ i).iso.inv⟩, ⟨ha, ?_, hp⟩⟩
  intro k i
  change XP _ _ _ ((e k i ≫ₐ (hi _ i).iso.inv) ≫ₐ (hi _ i).iso.hom)
  rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  exact he k i

variable (I : Inner D c bare plus wx wy XP YP Ω area)
  {m : BoothCuts y p} {up : Mosaic yp p}
  {f : ∀ j, Mor (yp.wire (up.tile j)) (y.wire (m.mosaic.tile j))}
  {r : Runner x ι mx t}
  (R : Climbs XP pos (n + c.shift) r) (T : Trail YP n m up f)

include I R T

omit [Finite τ] [Finite ι] in
theorem heat (t₀ : Trek D c wx pos XP n mx t) : Heat g r m bare plus up f := by
  have login (j k i ω) :
      (_ ◁ₐ (r.mount k i).hom).pull (g.d.ker j _ ω) = bare.ker _ _ ω := by
    rw [← C.pull (R.yaw k i), ← Mor.seq_pull, ← wl_seq,
      IsoA.hom_inv, tMap_aid, Mor.aid_pull]
  refine ⟨C.bare_good, I.plus_good, t₀.ski, T.ski, T.image, T.edge,
    fun _ => login _, fun j k i ω => ?_⟩
  rw [← wr_seq_wl, Mor.seq_pull, login, I.pull (T.pay j)]

omit [Finite τ] [Finite ι] [Module ℝ W] in
theorem carry [TensorExact S] (hn : 0 < n) (hz : 0 < n + c.shift) {ω} (hω : ω ≤ Ω)
    (k i j) :
    let w := wx (mx.tile (t.pt i)) + wy (m.mosaic.tile j)
    collision g ω (r.step k i) (m.mosaic.tile j) (m.cut j) ≤
      area ω * (D.B w - c.G w n) := by
  dsimp only
  let u := (r.mount (k+1) i).inv
  let l := m.mosaic.tile j
  let w := x.wire (r.plain (k+1) i)
  have cut : (y.wire l ◁ₐ u).push (m.pad j w) = (f j ▷ₐ _).range := by
    rw [BoothCuts.pad, ← T.image, (tRight_exact _).sub_range, ← Mor.range_seq]
    change ((f j ▷ₐ w) ≫ₐ _ ◁ₐ u).range = _
    rw [wr_seq_wl, ← wl_seq_wr]
    exact ((tLeft _).iso (r.mount (k+1) i)).inv_epic.range_seq _
  let send := fun U => send_cost (Ω := ω) (y.wire l ◁ₐ u) (C.pull (R.yaw _ i) l) (U := U) rfl
  unfold collision cost
  unfold BoothCuts.pad at cut
  rw [send, send, Mor.push_sup, cut, ← Mor.range_seq, ← wl_seq]
  exact I.carrier hn hz hω (R.pay k i) (T.pay j)

variable [TensorMeasured S]
  (X : Trek D c wx pos XP n mx t)
  (Y : Pass g D wy n m.mosaic)
  (B : Reader g D value n m)
include X Y B

omit [Finite ι] in
theorem play
    (hn : 0 < n) (hz : 0 < n + c.shift) {ω} (hω : ω ≤ Ω) {err : ℝ}
    {gate : Gate (mx.tile (t.pt (base t)))}
    (battery : len S gate.battery = 1)
    (input : len S gate.input = D.κ * area ω)
    (loss : ∑ᶠ j : Box p b, rk ((y.wire (m.mosaic.tile (face j)) ◁ₐ gate.f).pull
        (amp gate.battery (bare.ker (m.mosaic.tile (face j)) _ ω))) ≤ err) :
    Round g D ω c (area ω) n value err r.chain m (r.gate gate) := by
  have H := C.heat I R T X
  exact
    { ticket := Y.ticket
      cut := B.cut
      core := B.core
      reads := B.reads
      low := layer_zero t
      high := X.bino.high
      ends := X.bino.ends
      alternating := X.bino.alternating
      fee := hz
      pos := by
        intro k hk
        have : 0 < Nat.card (t.Layer (k+1)) := by
          rw [layer_card]
          exact Nat.choose_pos (by rwa [← X.bino.last])
        obtain ⟨i⟩ := (Nat.card_pos_iff.mp this).1
        change r.pos k g.i = _
        rw [R.agree k i]
        exact C.axis (R.pay k i)
      square := H.square
      step := by
        intro k i
        change Paid g (r.pos k) _ (r.step k i)
        rw [R.agree k i]
        exact C.pays (R.yaw _ i) (R.pay k i) _
      maps := H.maps
      x_bare := H.x_bare
      x_cut := H.x_cut
      y_cut := H.y_cut
      whole _ := by rw [C.whole, Y.width]
      exact_cost := B.exact_cost
      base _ := by rw [H.mass C.game_good, C.mass, X.low, Y.width]
      bill_base j := by
        rw [H.bill, mass_eq_cost I.plus_good]
        rw [send_cost _ (I.pull (T.pay (face j)) _) (Mor.push_top _)]
        simpa only [X.low, Y.width] using
          I.bound (i := mx.tile (t.pt (base t))) hn hz hω (T.pay (face j))
      paid k i j := by
        change g.d.mass _ (r.paid k i) _ = _
        rw [C.paid (R.pay k i), X.high, Y.width]
      bill_high k i j := by
        simpa only [X.high, Y.width] using C.carry I R T hn hz hω k i (face j)
      battery := battery
      input := input
      loss := by simpa only [H.loss] using loss }

omit I R T X Y B

public theorem bin [TopologicalSpace W] [PartyAPI.{u,v}]
    (h : Week g D c bare wx wy pos XP Ω area value) :
    Bin g.batch D Ω area c value := by
  obtain ⟨_,good⟩ := C.game_good
  obtain ⟨w,hw,scales⟩ := h.scales
  refine ⟨h.exc, w, hw, fun ε he => (scales ε he).mono ?_⟩
  rintro n ⟨yp,plus,YP,I,hn,hz,σ,dv,q,mx,t,m,X,Y,B,⟨up,f,T⟩,P,err,sum,gates⟩
  obtain ⟨r,R⟩ := C.climb X
  refine ⟨P,err,sum,fun ω hω => ?_⟩
  obtain ⟨gate,battery,input,loss⟩ := gates ω hω
  exact PartyAPI.round (C.play I R T X Y B hn hz (P.le hω) battery input loss)
    good C.cover C.unit

end Camp
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.WinterClub
