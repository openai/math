module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Bow
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Negative hinge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}

namespace Bow

variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} {V : Alphabet}

variable (d : Bow F C w y V)

private lemma tag_free (P : Packet p.N c.d) (g : Equiv.Perm d.roll)
    (hg : ∀ a, (g a).1 = a.1) :
    rename g (S.run (.left _ _) (d.q P)) = S.run (.left _ _) (d.q P) := by
  rw [q, ← C.tag_trans, rename_tag]
  refine d.jig.climate.tag_eq_hot d.jig.u_pos.le (fun a z ↦ ?_)
  change (d.tagPort P).get (g a).1 = (d.tagPort P).get (g z).1 ↔ _
  rw [hg,hg]
  rfl

private lemma spark_free (P : Packet p.N c.d) (g : Equiv.Perm d.roll)
    (hg : ∀ a, (g a).1 = a.1) :
    rename g (stack (d.spark P) (C.thermal _ (-p.u))) =
      stack (d.spark P) (C.thermal _ (-p.u)) := by
  rw [spark, base, stack_left, stack_thermal d.jig.climate, rename_sum,
    rename_thermal d.jig.climate, ← C.tag_trans, rename_tag]
  congr 1
  refine d.jig.climate.tag_eq_hot d.jig.u_pos.le (fun a z ↦ ?_)
  change (d.binPort P).get (g a).1 = (d.binPort P).get (g z).1 ↔ _
  rw [hg,hg]
  rfl

variable [Noise.Channels]

def head (P : Packet p.N c.d) (g : Equiv.Perm d.roll) (a : d.roll) (u : y.Noise) :=
    ((d.tagPort P).get (g a).1, y.read (g a).2 u)

lemma head_fast (P : Packet p.N c.d) {g k : Equiv.Perm d.roll}
    (hc : Close (err c.L) (d.head P g) (d.head P k)) :
    mist (rename g (stack (d.q P) d.jig.fog)) (rename k (stack (d.q P) d.jig.fog)) ≤
      c.z (-100000000) := by
  have h (e) : Sounds C p.u (rename e (stack (d.q P) d.jig.fog)) (d.head P e) :=
    (d.jig.fog_sounds.stack_tag d.jig.climate _ d.jig.u_pos.le).rename d.jig.climate e
  refine (mist_le_dist ..).trans (d.jig.fast (h _) (h _) hc ?_)
  rw [bulk_prod]
  change bulk p.mask + bulk (y.frame p.n) ≤ _
  tropical [d.jig.mask_huge,d.jig.grid_huge,d.jig.big.stock,
    bulk_nonneg p.mask,bulk_nonneg (y.frame p.n)]

omit [Noise.Channels] in
lemma shield (i : f.Pane f.positive.flip b) (g k : Equiv.Perm d.roll)
    (hg : ∀ a, (g a).1 = a.1) (hk : ∀ a, (k a).1 = a.1)
    (hc : let x := stack (d.q (w.packet _ _ i)) d.jig.fog
      mist (rename g x) (rename k x) ≤ c.z (-100000000)) :
    (d.tri b).Shield d.jig.film i g k := by
  refine ⟨C.thermal _ (-p.u), d.jig.fog, 0, add_zero _, fun _ ↦ ?_, hc, ?_⟩
  · exact (d.spark_free _ _ hg).trans (d.spark_free _ _ hk).symm
  · simp [tri, stack, rename]


lemma pass (i : f.Pane f.positive.flip b) {Q : Packet p.N c.d}
    (hm : (w.packet _ _ i).Match Q c.L p.n) :
    (d.tri b).Pass d.jig.film i (d.gate i) (d.lift Q) := by
  refine ⟨d.lift Q,d.shield i _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) ?_,fun _ ↦ rfl,?_,?_⟩
  · dsimp only
    rw [mist_comm]
    apply d.head_fast
    exact (d.estimates.replace hm d.digit d.small).pre (.prodAssoc ..)
  · change mist (rename _ (S.run _ (d.q _))) _ ≤ _
    rw [d.tag_free _ _ (fun _ ↦ rfl)]
    exact (mist_self _).trans_le (c.z_pos _).le
  · simp [tri, rename]

lemma shield_turn (hb : FitsBand c.horizon b) (i : f.Pane f.positive.flip b)
    {U} (hr : Rotates p.n U (w.model _ _ i) (f.v _ _ i)) :
    (d.tri b).Shield d.jig.film i ((d.turn U).trans (d.gate i)) (d.lit i) := by
  rw [Frame.Paint.model, ite_eq_right (by cases f.positive <;> decide)] at hr
  refine d.shield i _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (d.head_fast _ ?_)
  exact d.estimates.rotate (d.jig.paint.bounded _ _ hb i) hr
    (d.tagPort (w.packet _ _ i)).get (fun x ↦ d.digit x.1) (fun x ↦ d.small _)


def pulse (P Q : Packet p.N c.d) : S.Flag d.roll :=
    rename (d.lift Q) (stack (d.spark P) d.jig.film)

lemma pulse_tail (P Q : Packet p.N c.d) :
    Tail (d.pulse P Q) (c.M^400) := by
  rw [pulse, rename, Tail.run_iff]
  refine (((Tail.run_iff _).mpr (d.spark_tail P)).add
    ((Tail.run_iff _).mpr d.jig.film_tail)).mono ?_
  tropical [d.jig.big.start]

lemma activates {P Q : Packet p.N c.d} (hm : P.Match Q c.L p.n) :
    mist (d.pulse P Q) (d.pulse P P) ≤ c.z (-100000000) := by
  rw [pulse, pulse, Jig.film, spark, base, stack_add, stack_thermal d.jig.climate,
    rename_sum, rename_sum, rename_thermal d.jig.climate,
    rename_thermal d.jig.climate, mist_comm]
  apply (mist_le_dist ..).trans
  apply (dist_sum_left ..).trans
  have h := d.jig.fog_sounds.stack_tag d.jig.climate (d.binPort P) d.jig.u_pos.le
  refine d.jig.fast (h.rename d.jig.climate _) (h.rename d.jig.climate _) ?_ ?_
  · exact (d.estimates.activate hm).snd.pre (.prodAssoc ..)
  · rw [bulk_prod]
    change bulk d.bucket + bulk (y.frame p.n) ≤ _
    tropical [d.bucket_huge,d.jig.grid_huge,d.jig.big.stock,
      bulk_nonneg d.bucket,bulk_nonneg (y.frame p.n)]

lemma produces (hb : FitsBand c.horizon b) :
    (d.tri b).Produces d.jig.film w d.lit := by
  refine ⟨d.gate, fun i ↦ d.pulse (w.packet _ _ i) (w.packet _ _ i),
    fun i ↦ d.lift (w.packet _ _ i), ?_, d.turn, fun i _ ↦ d.shield_turn hb i⟩
  exact ⟨fun _ ↦ d.pulse_tail .., fun _ _ hc ↦
    d.activates (d.jig.neg_match (d.jig.big.fuel_fits _) hc),
    fun i _ hc ↦ d.pass i (d.jig.neg_match hb hc)⟩

omit [Noise.Channels] in
lemma fixed (i : f.Pane f.positive.flip b) (t : ℝ) :
    let x := S.run (.left d.tape d.grid) (C.tag (.right V p.mask) t)
    rename (d.lit i) x = x := by
  dsimp only
  rw [← C.tag_trans, rename_tag]
  congr 1
  ext

  rename_i z a
  apply (d.lit i).injective
  change (d.lit i) ((d.lit i).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

def out (b : Band) : (d.slot b).Flag d.roll :=
  pivot (f.pix _ b) d.jig.film d.lit (d.plain b)

lemma ticket (hb : FitsBand c.T b) {R} (hr : Radius c R) :
    f.Target F f.positive.flip b 0 R ((d.slot b).adjoin (d.plain b) d.jig.film) ∧
      Ticket f.positive.flip R (1+1+1) (d.out b) := by
  obtain ⟨u,h⟩ := d.paid hb hr
  have v := d.jig.venue hb
  have hp := (h.mono (by tropical [d.jig.big.start])).ticket v hr
  have hd := d.jig.film_tail.mono (show _ ≤ c.M^300 by tropical [d.jig.big.start])
  have ht := (d.produces (d.jig.big.fits hb)).ticket v hr d.jig.paint hd h
  obtain ⟨hw,hc⟩ := d.mask_tail (.right V p.mask)
  have hcst : c.M^100 ≤ c.M^500 := by tropical [d.jig.big.start]
  constructor
  · have hpt := (hp.add (Ticket.play v hr hc hcst)).add (Ticket.play v hr hw hcst)
    have hd' := Ticket.play (s := f.positive.flip) v hr hd (by tropical [d.jig.big.start])
    exact ((hpt.run _).add (hd'.run _)).exact_target v hr (by norm_num)
  · refine Ticket.pivot_add v hr ?_ hw hcst (fun i ↦ d.fixed i _)
    exact Ticket.pivot_add v hr ht hc hcst (fun i ↦ d.fixed i _)

end Bow

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
