/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Console
public import OAI.NumberTheory.RankCircuits.Harp.Encore
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Loop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

variable {I A : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {u : Query z.E I} {X : z.Z.Pt}
  {a : QPack z.E I A}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}

variable {z}

theorem Sounding.playing (r : z.Sounding g P X)
    (clear : ∀ i, P.Clear g (a i)) :
    z.Playing g P X a := fun i => r.plays (clear i)

theorem Sounding.concert (r : z.Sounding g P X) :
    z.ConcertLaw g P X :=
  fun ca cd => compare_yield ⟨r.gentle,r.fits⟩ r.pitch
    (r.playing (z.pegs_clear r.pitch))
    (r.playing ca.clear) ca (r.playing cd.clear) cd

namespace Venue

lemma stage (s : z.Venue g Z) (m : Loss.Mute z.sounds L) (w) :
    z.Stage g (L.prox w Z) := ⟨s.prox m w,s.fits L w⟩

theorem playing [topS.Small A] (s : z.Venue g Z)
    (m : ∀ i, Loss.Mute z.sounds (z.plunk P (a i)))
    (e : Loss.Exposed g z.sounds (Loss.rsum (fun i => z.plunk P (a i))) L) (w) :
    z.Playing g P (L.prox w Z) a :=
  fun i => ((Loss.part_rsum m (by legal) i).exposed.trans e).responsive s.studio w

variable [topS.Small I]

theorem playing_pegs (s : z.Venue g Z)
    (e : Loss.Exposed g z.sounds (z.poolLoad P) L) (w) :
    z.Playing g P (L.prox w Z) P.pegs :=
  s.playing (z.mute_pegs P) e w

open IPred

private theorem uncover [HFinite A] [HFinite I]
    (s : z.Venue g Z) (r : P.ConcertPitch g)
    (e : Loss.Exposed g z.sounds (z.poolLoad P) L)
    {v} (f : BeatPrice g v)
    (one : ∀ i, spans v a i = 1)
    (ca : P.Bright g a (spans v a))
    {k : Counts (pins I)}
    (cd : P.Bright g P.pegs (volumes v P.pegs k))
    (pay : Pays (P.lines a) (P.lines (repeatBy k P.pegs)))
    (same : ∀ b i j,
      P.gram a (spans v a) b i j = P.gram P.pegs (volumes v P.pegs k) b i j)
    (w) :
    ∀ i, z.Disclosed g Z L w (z.plunk P (a i)) := by
  have := ca.small
  have : topS.Small A := ca.small.mono s.studio.le
  have n : alto.Small A := ca.small.mono r.scope.lt_alto
  let c := volumes v P.pegs k
  let summary := Loss.rsum (fun i => tuning (c i) • z.plunk P (P.pegs i))
  have l : Loss.Exposed g z.sounds summary L :=
    (Loss.exposed_weights (z.mute_pegs P) (fun i => tuning (c i))
      (fun i => by rtrop +zetaDelta only [cd.mod i,r.scope])).trans e
  have eq (X) : summary X = z.yieldSum P X P.pegs c := by
    unfold summary
    rw [Loss.rsum_apply (by legal), yieldSum]
    focus_sum; intro i
    rw [Loss.smul_apply,max_eq_left (tuning_pos (cd.nonneg i))]
  have mute := fun i => z.mute_plunk (ca.valid i)
  intro i
  refine s.studio.loop (F:=fun i => z.plunk P (a i)) l mute (by legal) ?_ ?_ i
  · intro T h g
    have axes := s.playing_pegs (e.trans h) w
    have cmp := compare_yield (s.stage h.big w) r axes (s.playing mute g w) ca axes cd
      (fun b i j => by rw [same]; rtrop)
    rw [eq,Loss.rsum_apply (by legal)]
    simpa only [yieldSum,one,tuning_one,one_mul] using cmp.symm
  · intro Y rise
    have b : z.Debit g P v a := ⟨n,ca.clear,by
      intro
      vfocus_sum; intro j
      rw [width,← spans_apply,one,tuning_one]; rtrop⟩
    have stage := s.stage e.big w
    have q := (s.playing_pegs e w).credit cd r.scope.lt_top (k:=k) (w:=v) (by intro; rtrop)
    have meter := ((q.up f stage rise).bid b f (stage.up rise) pay).meter
    rw [eq, ← show (fun i => z.width v (a i)) = (fun _ => 1) by
      funext; rw [width,← spans_apply,one,tuning_one]]
    exact meter

theorem concert_disclose
    (s : z.Venue g Z) (r : P.ConcertPitch g)
    (e : Loss.Exposed g z.sounds (z.poolLoad P) L)
    (w) (h : P.Clear g u) :
    z.Disclosed g Z L w (z.plunk P u) := by
  have := r.small.finite
  obtain ⟨a,k,⟨i,hit⟩,rates,one,ca,cd,pay,same⟩ := r.make_circuit h.toValid
  exact hit ▸ s.uncover r e (by trop only [h.fine,h.literal]) one
    ⟨ca,fun j => by rw [rates]; exact h.literal⟩
    ⟨cd,fun j => (z.pegs_clear r j).literal⟩ pay same w i

end Venue

variable (z)

/-- The pitch contract is fulfilled. -/
theorem pitchEngine : z.PitchEngine where
  compare := Sounding.concert
  disclose s r e w _ h := s.concert_disclose r e w h

end OAI.NumberTheory.RankCircuits.Archive
