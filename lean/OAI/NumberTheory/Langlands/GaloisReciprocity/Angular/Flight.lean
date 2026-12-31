module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Kite.Twine
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Positive hinge via masks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


private lemma serial {A : Alphabet} (g k : Equiv.Perm A) (x : S.Flag A) :
    rename (g.trans k) x = rename g (rename k x) := by
  change S.run ((pull k).trans (pull g)) x = _
  exact S.run_trans ..

namespace Kite

variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} {V : Alphabet}

variable (d : Kite F C w y V)

private lemma commute z a : (d.swing z).trans (d.shift a) = (d.shift a).trans (d.swing z) :=
  Equiv.ext fun _ ↦ rfl

variable [Noise.Channels]

/-- Controlling W-shifts by heated side information. -/
private lemma controlled {X : Type} [Finite X] [AddCommGroup X] (a)
    (n : Pos.Noise X) (r : d.tape → X) (o : d.grid → X)
    {x : S.Flag d.tape} (hx : Sounds C p.u x (fun z ↦ n.read (r z)))
    (hr : ∀ z, r (d.shift a z).1 = r z.1 + o z.2) :
    let H := stack x (C.thermal d.grid p.u)
    rename (d.shift a) H = H := by
  have h := hx.leftStack d.jig.climate d.grid d.jig.u_pos.le
  apply (h.rename d.jig.climate _).unique
  let g := steer (B := .ofFinite X) fun u ↦ Equiv.addRight (o u)
  refine (h.out d.jig.climate g).change (fun z v ↦ Prod.ext rfl ?_)
  change r z.1 + n.jitter v + o z.2 = r (d.shift a z).1 + n.jitter v
  rw [hr, add_right_comm]


lemma shield (i : f.Pane f.positive b) z a :
    (d.tri b).Shield 0 i (d.swing z) ((d.swing z).trans (d.shift a)) := by
  let h := C.thermal d.grid p.u
  refine ⟨h,h,C.thermal _ (-(p.u+p.u)), ?_, fun j ↦ ?_, ?_, ?_⟩
  · rw [← d.jig.climate.thermal_add, ← d.jig.climate.thermal_add, add_neg_cancel,
      d.jig.climate.thermal_zero]
  · rw [serial]
    apply congrArg (rename _)
    let k := (w.packet _ _ j).β
    exact (d.controlled a _ _ (fun u ↦ dye k (a u))
      ((d.burst_sounds false k).run d.jig.climate (.left _ V))
      (fun _ ↦ map_add (dye k) _ _)).symm
  · let k := (w.packet _ _ i).β
    have he := d.controlled a _ _ (fun u ↦ -Pos.trace (dye k (a u)))
      (d.buzz_sounds false k) (by
        intro u
        change d.encode u.1.2 - Pos.trace (dye k ((u.1.1 : W p.N c.d p.J) + a u.2)) =
          d.encode u.1.2 - Pos.trace (dye k u.1.1) + -Pos.trace (dye k (a u.2))
        rw [map_add,trace_add]
        abel)
    rw [serial]
    change rename _ (stack ((d.tri b).q i) h) = stack ((d.tri b).q i) h at he
    rw [he, mist_self]
    exact (c.z_pos _).le
  · rw [serial]
    exact congrArg (rename _) (d.shift_cool_stack a).symm


private lemma soft (i : f.Pane f.positive b)
    (g k : Equiv.Perm d.roll)
    (hc : let l := d.bar ((w.packet _ _ i).β)
      Usual (err c.L) (fun z => Pos.SmallZ c.L
        ((l.get (g z).1 : Z p.N p.J) - l.get (k z).1))) :
    let x := S.run (.left _ _) ((d.tri b).q i)
    mist (rename g x) (rename k x) ≤ c.z (-100000000) := by
  dsimp only
  have h := (d.buzz_sounds false (w.packet _ _ i).β).run d.jig.climate (.left _ d.grid)
  refine (mist_le_dist ..).trans (d.jig.quick
    (h.rename d.jig.climate g) (h.rename d.jig.climate k)
    ((d.noise.stable_z _).close _ _ _ hc) ?_ (by rw [two_mul]))
  change bulk p.cycles ≤ _
  tropical [d.jig.cycle_huge,d.jig.big.stock]

variable {θ : Fin p.J → ℝ} (he : Pos.Estimates p.N p.n y c.L w.ω θ)

def beat (θ : Fin p.J → ℝ) (v : Vec c.r) : Equiv.Perm d.roll :=
  d.swing (Pos.literal p.N y θ v)

def lit (θ : Fin p.J → ℝ) (i : f.Pane f.positive b) : Equiv.Perm d.roll :=
  d.beat θ (f.v _ _ i)

def gate (θ : Fin p.J → ℝ) (i : f.Pane f.positive b) : Equiv.Perm d.roll :=
  d.beat θ ((w.packet _ _ i).A w.ω)

def tilt (θ : Fin p.J → ℝ) (P : Packet p.N c.d) : Equiv.Perm d.roll :=
  d.shift (Pos.push y w.ω θ P)

include he

lemma pass (i : f.Pane f.positive b) {P : Packet p.N c.d}
    (hm : P.Match (w.packet _ _ i) c.L p.n) :
    (d.tri b).Pass 0 i (d.gate θ i) (d.tilt θ P) := by
  let Q := w.packet _ _ i
  let scalar : d.grid → Z p.N p.J := Pos.literal p.N y θ (Q.A w.ω)
  let move : d.grid → W p.N c.d p.J := Pos.push y w.ω θ P
  refine ⟨_, d.shield i scalar move, fun j ↦ ?_, ?_, ?_⟩
  · rw [stack_zero, d.commute, serial]
    exact congrArg (rename _) (d.swing_keeps ..)
  · have h0 (x : S.Flag d.roll) : rename (.refl _) x = x := S.run_refl _
    nth_rw 2 [← h0 (S.run _ _)]
    apply d.soft i
    refine (Usual.of_all ?_).mono (by unfold err; positivity)
    intro z
    let vz := d.encode z.1.2
    let wz : W p.N c.d p.J := z.1.1
    let l := dye (J := p.J) Q.β
    change Pos.SmallZ c.L
      (d.encode (d.encode.symm (vz + scalar z.2)) - Pos.trace (l (wz + move z.2))
        - (vz - Pos.trace (l wz)))
    rw [Equiv.apply_symm_apply,map_add,trace_add]
    have h : Pos.SmallZ c.L (scalar z.2 - Pos.trace (l (move z.2))) :=
      he.replace hm z.2
    convert h using 1
    abel
  · rw [serial]
    exact (congrArg (rename _) (d.shift_cool move)).trans (d.swing_keeps ..)

lemma shield_turn (hb : FitsBand c.horizon b) (i : f.Pane f.positive b)
    {U} (hr : Rotates p.n U (w.model _ _ i) (f.v _ _ i)) :
    (d.tri b).Shield 0 i ((d.turn U).trans (d.gate θ i)) (d.lit θ i) := by
  let Q := w.packet _ _ i
  have keep (x : S.Flag p.mask) :
      let z := S.run (.left _ _) (S.run (.left _ _) x)
      rename ((d.turn U).trans (d.gate θ i)) z = rename (d.lit θ i) z := by
    dsimp only [gate,beat,lit]
    rw [serial, d.swing_keeps, d.swing_keeps, d.turn_keeps]
  refine ⟨0,0,0, by simp,fun _ ↦ ?_, ?_, ?_⟩
  · rw [stack_zero]
    exact keep _
  · rw [stack_zero]
    apply d.soft
    rw [Frame.Paint.model, ite_eq_left rfl] at hr
    refine (he.rotate (d.jig.paint.bounded _ _ hb i) hr).snd.imp (fun z hz ↦ ?_)
    let s := Pos.literal p.N y θ (Q.A w.ω) ((y.rot U).symm z.2)
    let t := Pos.literal p.N y θ (f.v _ _ i) z.2
    let a := d.encode z.1.2
    let b := Pos.trace (dye Q.β z.1.1)
    change Pos.SmallZ c.L
      (d.encode (d.encode.symm (a+s)) - b - (d.encode (d.encode.symm (a+t)) - b))
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply, show a+s-b-(a+t-b) = s-t by abel]
    exact hz
  · rw [stack_zero]
    exact keep _


omit he
def pulse (θ : Fin p.J → ℝ) (Q : Packet p.N c.d) : S.Flag d.roll :=
  rename (d.tilt θ Q) (S.run (.left _ _) (S.run (.left _ _) (d.burst false Q.β)))

lemma pulse_tail (Q : Packet p.N c.d) :
    Tail (d.pulse θ Q) (c.M^400) := by
  rw [pulse,rename,Tail.run_iff,Tail.run_iff,Tail.run_iff]
  exact (d.burst_tail ..).mono (by tropical [d.jig.big.start])

include he

lemma activates (i : (f.fuelPix f.positive).pane)
    {P : Packet p.N c.d} (hm : P.Match (w.packet _ _ i) c.L p.n) :
    mist (rename (d.tilt θ P) (stack ((d.tri b).fire i) 0))
      (d.pulse θ (w.packet _ _ i)) ≤ c.z (-100000000) := by
  let Q := w.packet _ _ i
  have h := ((d.burst_sounds false Q.β).run d.jig.climate (.left _ V)).run
    d.jig.climate (.left _ d.grid)
  rw [stack_zero,mist_comm]
  refine (mist_le_dist ..).trans (d.jig.quick
    (h.rename d.jig.climate (d.tilt θ Q)) (h.rename d.jig.climate (d.tilt θ P))
    ((d.noise.stable_w _).close _ _ _ (Usual.of_all ?_)) ?_ ?_)
  · intro z
    let push := fun P : Packet p.N c.d ↦ Pos.push y w.ω θ P z.2
    let wz : W p.N c.d p.J := z.1.1
    change Pos.SmallW _ (dye Q.β (wz + push Q) - dye Q.β (wz + push P))
    rw [map_add,map_add,add_sub_add_left_eq_sub]
    exact he.activate hm _
  · change bulk p.mask ≤ _
    tropical [d.jig.mask_huge,d.jig.big.stock]
  · rw [two_mul]
    gcongr
    unfold err; positivity

lemma produces (hb : FitsBand c.horizon b) :
    (d.tri b).Produces 0 w (d.lit θ) := by
  refine ⟨d.gate θ, fun i ↦ d.pulse θ (w.packet _ _ i),
    fun i ↦ d.tilt θ (w.packet _ _ i), ?_, d.turn, fun i _ ↦ d.shield_turn he hb i⟩
  exact ⟨fun _ ↦ d.pulse_tail _, fun i _ hc ↦
    d.activates he i (d.jig.pos_match (d.jig.big.fuel_fits _) hc),
    fun i _ hc ↦ d.pass he i (d.jig.pos_match hb hc)⟩

omit he

def out (θ : Fin p.J → ℝ) (b : Band) :=
    pivot (f.pix f.positive b) 0 (d.lit θ) (d.plain false _ b)

lemma takes (hθ : ∀ j, p.N * |θ j| ≤ p.n * exp (-(c.k:ℝ) * c.T))
    (hb : FitsBand c.T b) {R} (hr : Radius c R) :
    Ticket f.positive R (1+1) (d.out θ b) := by
  have h := d.jig.mesh.pos d.jig.scale d.jig.paint.tone (θ := θ) (fun j ↦
    (hθ j).trans (by rw [div_eq_mul_inv]; gcongr; exact d.jig.little))
  exact d.ticket hb hr (d.produces h (d.jig.big.fits hb))
    (fun _ ↦ d.swing_keeps ..)

end Kite

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
