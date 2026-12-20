/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Costs

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open Pool
variable {I A B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X Y : z.Z.Pt}
  {a : QPack z.E I A} {c : A ⟶ᵢ ℝˢ}
  {d : QPack z.E I B} {e : B ⟶ᵢ ℝˢ}

def tap (s : Rod z.E) (q : ℝˢ) (i : fixed Bool) : Loss z.Z :=
  z.peep s (basicPick z.E i) q

def duet (s : Rod z.E) (q : ℝˢ) : Loss z.Z :=
  (2⁻¹ : topS.R) • (z.tap s q (std false) + z.tap s q (std true))

@[legal] theorem legal_tap : Legal z.tap := by unfold tap; legal
@[legal] theorem legal_duet : Legal z.duet := by unfold duet; legal

theorem mute_tap (s q i) : Loss.Mute z.sounds (z.tap s q i) :=
  z.mute_peep _ (priced_basic _ _) _

theorem mute_duet (s q) : Loss.Mute z.sounds (z.duet s q) :=
  ((z.mute_tap _ _ _).add (z.mute_tap _ _ _)).smul _

theorem pair_eq (s) {q} (h : Literal z.E q) (b) :
    (2⁻¹ : topS.R) •
      (z.ping (probeLine s (basicPick z.E (std false))) q +
       z.ping (probeLine s (basicPick z.E (std true))) q) =
      topS.res ((4 * q)⁻¹) • z.harp.band (topAudible b) (dual s) := by
  rw [Instrument.band_dual]
  unfold ping
  rw [← Loss.scale_add_loss, tuning_eq (by trop)]
  rw [Loss.scale_collapse _ _ (by rtrop)]
  rw [show (2⁻¹ : topS.R) * topS.res ((2*q)⁻¹) = topS.res ((4*q)⁻¹) by
    xrtrop]
  simp [harp_note]

theorem duet_eq (s) {q} (h : Literal z.E q) (b) :
    z.duet s q = topS.res ((4 * q)⁻¹) • z.harp.band (topAudible b) (dual s) := by
  unfold duet tap
  rw [z.peep_literal _ _ h, z.peep_literal _ _ h]
  exact z.pair_eq _ h _

theorem dense_chord (s q hq) :
    z.harp.dense (chord s q hq) = z.duet s q := by
  unfold Instrument.dense duet tap peep
  rw [Instrument.band_chord, ← Loss.rsum_smul (by legal),
    ← Loss.rsum_add (by legal) (by legal), ← Loss.rsum_smul (by legal)]
  congr 1
  funext i
  rw [Instrument.band_partChord,chirp,chirp]
  split
  · exact (z.pair_eq _ (literal_total _ hq _) _).symm
  · ext
    simp [Loss.smul_apply]

open Stencil in
theorem dense_stem (r) {t} (ht : |t| ≤ clockCap) {s} (hs : Sized s) :
    z.harp.dense (stem z.E r t s) =
      z.duet (Stencil.rod z.E r s) (Stencil.rate s z.E r t) := by
  rw [stem_eq z.E r ht hs,dense_chord]

private theorem sum_bool {f : fixed Bool → topS.R} (h : Legal f) :
    Scale.sum f = f (std false) + f (std true) := by
  rw [← Scale.sum_spike (std false) (f (std false)),
    ← Scale.sum_spike (std true) (f (std true))]
  focus_sum; intro b
  have : b = std false ∨ b = std true := by standardize; cases b <;> simp
  have : std false ≠ std true := by standardize; simp
  grind

theorem poolLoad_eq [topS.Small I] [HFinite I] (P : Pool z.E I) :
    z.poolLoad P =
      (2 : topS.R) • Loss.rsum (fun i => z.duet (P.root i) (P.rate i)) := by
  ext X
  rw [poolLoad, Loss.rsum_apply (by legal), Scale.sum_prod (I:=I) (J:=fixed Bool) (G:=topS) (by legal),
    Loss.smul_apply, Loss.rsum_apply (by legal)]
  focus_sum; intro i
  rw [sum_bool (by legal)]
  simp only [duet,tap,plunk,pegs_apply,peg_rate,peg_test,peg_rod,
    ifst_ipair,isnd_ipair,Loss.smul_apply,Loss.add_apply]
  cash

namespace Resonates

variable {z}

/-- Cost in scaled-vector coordinates. -/
theorem costs_peep (r : z.Resonates g P X) (v : Slant I) {T} (p : Priced T)
    {q} (f : Fine z.E g q) (m : ∀ b i, g.Mod (P.factor q i * v b i)) :
    r.Costs (z.peep (P.rod v) T q X)
      (fun b i j => (P.factor q i * v b i) * (P.factor q j * v b j)) := by
  have h : P.Valid g (Query.mk v T q) := by constructor <;> simp [shape, *]
  simpa only [plunk,shape,Query.rate_mk,Query.vec_mk,Query.test_mk] using r.costs_plunk h

theorem costs_duet (r : z.Resonates g P X) (v : Slant I)
    {q} (f : Fine z.E g q) (m : ∀ b i, g.Mod (P.factor q i * v b i)) :
    r.Costs (z.duet (P.rod v) q X)
      (fun b i j => (P.factor q i * v b i) * (P.factor q j * v b j)) := by
  have h := ((r.costs_peep v (priced_basic _ (std false)) f m).add
    (r.costs_peep v (priced_basic _ (std true)) f m)).scale (2⁻¹)
  refine h.adjust ?_ ?_
  · rw [duet,Loss.smul_apply,Loss.add_apply]
    unfold tap
    xrtrop only [r.ready.scope]
  · intro b i j; ring_nf; trop

end Resonates

end Archive
end OAI.NumberTheory.RankCircuits
