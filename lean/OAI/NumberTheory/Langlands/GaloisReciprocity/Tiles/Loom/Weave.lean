module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom.Bale
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom.Switch

/-!
# Switching in the frame
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
open Logic.Langlands.Pulse Shear

section
variable {A : Alphabet} [AddCommGroup A]

private def turn (A : Alphabet) [AddCommGroup A] : Port (A.prod A) (A.prod A) where
  get b := (b.2, -b.1)
  put _ w := (-w.2,w.1)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := rfl

private def lift (A : Alphabet) [AddCommGroup A] : Port (A.prod A) (A.prod A) where
  get b := (b.1,b.2-b.1)
  put _ w := (w.1,w.2+w.1)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := rfl

private lemma turn_x : (x A).trans (turn A) = y A := by ext; simp [x,y,turn]
private lemma lift_x : (x A).trans (lift A) = z A := by ext; simp [x,z,lift]

private def up (A : Alphabet) [AddCommGroup A] : Port A (A.prod A) where
  get b := b.2 + b.1
  put b t := (t-b.2,b.2)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := rfl

/-- Full mount; coarse getter is a coset. -/
structure Pattern (D : Drum A) : Prop where
  inj : Function.Injective D.mount.get
  coarse (u v a : A) :
    let g := (D.root.trans D.mount).get
    g (u-a) = g (v-a) ↔ g u = g v


private lemma eq_lines {L : Mill} {C : Climate L.S} {D : Drum A}
    (h : Pattern D) (c : C.Valid) (a : 0 ≤ D.amp) :
    axis L D C = lines L.F.board C D.amp (D.root.trans D.mount) := by
  have hot : D.full C = C.thermal A D.amp := by
    rw [Drum.full,← Climate.tag_refl]
    exact c.tag_eq_hot a fun _ _ => h.inj.eq_iff
  have cold : D.cold C = C.thermal A (-D.amp) := by
    rw [Drum.cold,← Climate.tag_refl]
    exact c.tag_eq_cold (neg_nonpos.mpr a) fun _ _ => iff_of_true (by
      apply h.inj; exact Port.get_put ..) rfl
  simp [axis,lines,hot,cold,Drum.low,Drum.tag]

end

variable [Scope] [Clock] {A B : ∀ [Tick], Alphabet}

private lemma adjust {R : ∀ [Tick], Rack} {a b : ∀ [Tick], Axis R A}
    {p : ∀ [Tick], Two A B}
    (h : Shifts b p) (e : Often (a = b)) : Shifts a p := by
  refine ⟨h.xy,h.kn,
    (hazy_of_eq ?_).trans (h.full.trans (hazy_of_eq ?_)),
    (hazy_of_eq ?_).trans (h.cold.trans (hazy_of_eq ?_)),
    (hazy_of_eq ?_).trans (h.cold'.trans (hazy_of_eq ?_)),
    (hazy_of_eq ?_).trans (h.joint.trans (hazy_of_eq ?_)),
    (hazy_of_eq ?_).trans (h.coarse.trans (hazy_of_eq ?_))⟩
  all_goals pulse [e] with e; rw [e]

variable {L : ∀ [Tick], Mill} {C : ∀ [Tick], Climate L.S}
variable {D : ∀ [Tick], Drum A} (w : Often L.Works) (g : Gauge D C)

include w in
omit [Clock] in
private lemma plaid {p q : ∀ [Tick], Port A B} (h : Often (p.Apart q)) :
    Plaid L.F.board.toRack p q where
  fabric := by
    pulse [w,h] with w h
    exact ⟨w.sound.board_rank,w.sound.board_indep h⟩

variable [∀ [Tick], AddCommGroup A]
include w g

lemma shifts (t : Often (Pattern D)) :
    Shifts (axis L D C) (pair A) :=
  adjust (switch_pair _ (D.root.trans D.mount)
    (plaid w (by pulse; exact Port.apart _ _))
    (plaid w (by pulse; exact kn _)) g.climate g.drum.amp (by
      pulse [t] with h; exact h.coarse))
    (by
      pulse [t,g.climate,g.drum.amp] with t c a
      exact eq_lines t c a)

variable {J : Type} [Fintype J] [Nonempty J]
  {R : ∀ [Tick], Reel L D .low J} {S : ∀ [Tick], Reel L D .high J}

omit w g in
/-- Low-high crossings in the plus and minus words. -/
def Slope (C : ∀ [Tick], Climate L.S) (R : ∀ [Tick], Reel L D .low J)
    (S : ∀ [Tick], Reel L D .high J) (δ : HR) : Prop :=
  ∀ p : ∀ [Tick], Port A (A.prod A),
    Often ((∀ b, p.get b = b.2 - b.1) ∨ (∀ b, p.get b = b.2 + b.1)) →
      -δ ≤ dot (L.F.board.run (x A) (R.center C)) (L.F.board.run p S.z)


private lemma slope_twist
    {δ : HR} (s : Reel.Runs C S) (h : Slope C R S δ) (t : Tame (R.center C))
    (i : ∀ [Tick], Port (A.prod A) (A.prod A))
    {p q : ∀ [Tick], Port A (A.prod A)}
    (e : Often ((x A).trans i = p))
    (f : Often (∀ b, ((up A).trans i).get b = q.get b)) :
    -δ ≤ dot (L.F.board.run p (R.center C)) (L.F.board.run q S.z) := by
  have a := h (up A) (by pulse; exact Or.inr fun _ => rfl)
  rw [← dot_run i] at a
  simp only [← Rack.run_trans] at a
  have e' : Hazy (L.F.board.run ((x A).trans i) (R.center C))
      (L.F.board.run p (R.center C)) := by
    apply hazy_of_eq; pulse [e] with e; rw [e]
  rwa [e'.gsubst_dot₂ (same w g s f) (t.run _) (s.steam.tame.run _)] at a

lemma slant {e : HR} (s : Reel.Runs C S)
    (a : Stitch (ink D.l) e (knot C R S))
    (h : Slope C R S (e^2)) :
    Slant (ink D.l) e (pair A) (knot C R S) := by
  have ey : Hazy (L.F.board.run (n A) S.z) (L.F.board.run (y A) S.z) :=
    same w g s (by pulse; exact fun _ => rfl)

  have ex : Hazy (L.F.board.run (z A) S.z) (L.F.board.run (x A) S.z) :=
    same w g s (by pulse; exact fun _ => rfl)
  refine ⟨a,ey,ex,?_,?_,h (k A) (by pulse; exact Or.inl fun _ => rfl),
    slope_twist w g s h a.c.tame (turn A) (by pulse; exact turn_x) ?_,
    slope_twist w g s h a.c.tame (lift A) (by pulse; exact lift_x) ?_⟩
  · have e : Hazy (L.F.board.run (j A) (axis L D C).L)
        (L.F.board.run (k A) (axis L D C).L) := by
      apply hazy_of_eq
      pulse [g.climate,g.drum.amp] with c a
      simp only [axis,← Screen.play_run,Drum.low,Drum.tag,← Climate.tag_trans]
      exact congrArg L.F.board.play (c.tag_eq_hot a fun _ _ => Iff.rfl)
    exact le_of_eq (((plaid w (by pulse; exact (jz _).symm)).clear a.q a.l).symm.trans
      (ex.gsubst_dot₂ e (s.steam.tame.run _) (a.l.tame.run _)))
  · exact le_of_eq (((plaid w (by pulse; exact (kn _).symm)).clear a.q a.l).symm.trans
      (ey.gsubst_dot (a.l.tame.run _)))
  · pulse; simp [pair,k,up,turn,sub_eq_add_neg,add_comm]
  · pulse; simp [pair,n,up,lift]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
