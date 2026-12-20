module
public import OAI.NumberTheory.RankCircuits.Ukulele.Mix
public import OAI.NumberTheory.RankCircuits.Ukulele.Finger
public import OAI.NumberTheory.RankCircuits.Ukulele.Chord
public import OAI.NumberTheory.RankCircuits.Glaze.Plate
public import OAI.NumberTheory.RankCircuits.Harp.Drive
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Uke Igneous NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive)

def ukeSpool : Spool z.scope where
  wheel := z.finger
  ok := z.finger_ht.1
  ht := z.finger_ht.2
  slim := by
    have lo : 1 ≤ (hcard z.lanes : ℝˢ) := by
      have i := z.main.finite; have j := z.main.nonempty
      change 1 ≤ (hcard z.main.L : ℝˢ)
      standardize with i j; exact_mod_cast Nat.card_pos
    have hi := z.lanes_card
    have b : 0 ≤ hlog (hcard z.lanes) ∧ hlog (hcard z.lanes) ≤ hlog (Cloud 640000000) := by
      standardize with lo hi
      exact ⟨Real.log_nonneg lo,Real.log_le_log (by linarith) hi⟩
    trop

theorem finger_exchange (A : ActiveMat z.E) :
    z.mainLift A * z.ukeSpool.wheel = z.ukeSpool.wheel * z.mainLift A := by
  change z.mainLift A * z.finger = z.finger * z.mainLift A
  unfold mainLift Filing.finger Filing.digitLift
  rw [← (z.k.clones_ditto ..).mul,← (z.k.clones_ditto ..).mul, NF.ditto_comm]

/-- Spool restricted to integral-active action (total with laws on integral matrices). -/
def chords : Sound z.k (Active z.E) ((z.main.X hiSlot).End) where
  play A := z.ukeSpool.run (z.mainLift A)
  add a b := by
    rw [z.mainLift_clone.add]
    exact z.ukeSpool.run_add (z.mainLift_clone.ok a) (z.mainLift_clone.ok b)
  mul a b := by
    rw [z.mainLift_clone.mul]
    exact z.ukeSpool.run_mul (z.mainLift_clone.ok a) (z.mainLift_clone.ok b) (z.finger_exchange _)

theorem chords_zero : z.chords.play 0 = 0 :=
  (congrArg _ z.mainLift_clone.zero).trans z.ukeSpool.run_zero

theorem chords_one : z.chords.play 1 = 1 :=
  (congrArg _ z.mainLift_clone.one).trans z.ukeSpool.run_one

@[legal] theorem chords_legal : Legal z.chords.play := by
  change Legal (fun x => z.ukeSpool.run (z.mainLift x))
  legal

@[legal] theorem root_legal : Legal z.chords.root := by unfold Sound.root; legal

/-- Compatibility by narrowing input width, at this observation. -/
theorem run_ver {o : Obs z.main.G} (r : z.scope.Reads o)
    {A} (h : z.main.OK A) (t : z.main.ht A ≺ₐ[o.q.v] hiSlot.mu)
    (x : (z.main.X hiSlot).El o) : z.ukeSpool.run A x = z.main.ver hiSlot A x := by
  have l : z.main.Live hiSlot := by trop
  let w := hiSlot.mu - z.main.ht A
  have u : z.main.Width w := by unfold w; trop
  have e : w + z.main.ht A = hiSlot.mu := sub_add_cancel ..
  have b : w ≤ₐ[z.main.sharp.v] hiSlot.mu := by trop
  have p : z.main.Pass w hiSlot.mu A := ⟨u,l.mu,h,by trop⟩
  have q := Station.Scope.reduce_width r u (z.main.ht_nonneg _) t
  rw [e] at q
  let y := (z.main.V w).view _ (q (Zone.val_mem _ x))
  have k : z.main.vx w hiSlot.mu 1 y = x := by
    rw [← Zone.val_inj,z.main.vx_val (u.pass l.mu b),z.main.track_one,act_id]
    exact Zone.val_view ..
  rw [← k,z.ukeSpool.run_narrow p (by trop),
    ← z.main.ev_small l u b,← Hom.comp_apply,← z.main.ev_vx l p,z.main.ev_self l,Hom.id_comp]

/-- Full-resolution compatibility for height zero. -/
theorem run_ver_full {A} (h : z.main.OK A) (t : z.main.ht A ≤ 0) :
    z.ukeSpool.run A = z.main.ver hiSlot A := by
  have l : z.main.Live hiSlot := by trop
  have p : z.main.Pass hiSlot.mu hiSlot.mu A := ⟨l.mu,l.mu,h,by trop⟩
  rw [z.ukeSpool.run_small p]
  have e := z.main.ev_vx l p
  rwa [z.main.ev_self l,Hom.id_comp,Hom.comp_id] at e

end OAI.NumberTheory.RankCircuits.Archive
