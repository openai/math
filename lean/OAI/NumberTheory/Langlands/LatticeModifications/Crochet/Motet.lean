module

public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Sewing
public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.Equalizer
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
import OAI.NumberTheory.Langlands.Host

/-!
# Limit-pose album in one slot

Uses sewing and the ordinary mint. A gauge move on the strings
does not affect the needles (only marking changes; not pilot data).
We can gauge sides independently. Earnings at a touching valuation
are converted into physical units to give receipts on matching plates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open Wall AG FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {g : Rise l Unit} {D : Diadem g} {k : Crown D}
  {X : D.Rig} {D' b : ℕ} {ss : Finset Bool}

/-- A sighting of all vertices, at depth t. -/
structure Picks (q : l.Quake) {s : Bool} (P : l.Plate q.shape s)
    (x : q.String s) (t : ℝ) : Prop where
  vertex (i) : Coset.Close (Fr.ideal p t) (Coset.mk (AinfC p) (P.vertex i)) (x.lat i)
  aux (i) : Coset.Close (Fr.ideal p t) (Coset.mk (AinfC p) (fun _ : Unit => P.aux i)) (x.aux i)

lemma Played.receives {q : l.Quake} {M : Marks q.shape} {s : M.Side}
    {h : Neutral l.perm (q.profile s).word} {y : (q.scene s h).Framed}
    {sig : M.Song b} {f d t} {P : l.Plate q.shape s}
    (hy : Played M D' s y sig f d) (ht : t ∈ Set.Icc 0 d)
    (hready : ReadyTags (q.scene s h) t)
    (hp : Picks q P (y.strings ()) t) :
    M.Receives D' s P t sig f := by
  intro i w
  erw [P.frame_eq_bank]
  refine (hy _ ht hready i w).of_matches ?_
  cases i with
  | none => exact P.matches_main_bank _ _ (hp.vertex _) (hp.vertex _)
  | some i => exact P.matches_aux_bank _ _ (fun _ => hp.aux i)

def Target (D' : ℕ) (ss : Finset Bool) (z : g.Tags) (x : g.Sites z)
    (j : ↥ss → l.J) (sig : (Marks.single (g.y ()) ss).Song b)
    (f : (Marks.single (g.y ()) ss).Atom → ℝ) (d : ℝ) : Prop :=
  let q := g.quake z ()
  ∀ (s : ↥ss) (P : l.Plate (g.y ()) s), ∀ t ∈ Set.Icc 0 d,
    ReadyTags (g.scene (fun _ => s) z) t →
    Picks q P (q.shift (j s) ((x ()).string s)) t →
    (Marks.single (g.y ()) ss).Receives D' s P t sig f

set_option backward.isDefEq.respectTransparency.types false in
structure Motet (k : Crown D) (hX : k.on X) (D' : ℕ)
    (u : Album X.farm (Marks.single (g.y ()) ss) b) : Prop where
  valid : u.Valid
  tune : ∀ sig ∈ u.songs, Tuneful (M := Marks.single (g.y ()) ss) sig
  horiz (s : ↥ss) (i w) :
    let s' : Unit → Bool := fun _ => s
    u.horiz ((Marks.single (g.y ()) ss).usual s i w) =
      (k.dye X hX).strip s' ((g.shape s').deskMask () (((g.y ()).profile s).seat w))
  requests {z} (hz : D.Fits z) (x : g.Sites z) (y : (g.scene g.base z).Framed)
    (hy : y.strings = Rise.strings g.base x)
    {m t} (ht : X.M.Arrived X.r D.stamp.t y.pilot m t)
    (j : ↥ss → l.J) :
    u.asks (ht.touch D.A.positive) (fun sig f d =>
      Target D' ss z x j sig (D.A.depth • f) (D.A.depth * d))

private lemma move {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} (v : C.Framed) (j : R.JAll) :
    ∃ w : C.Framed, w.pilot.data = v.pilot.data ∧ w.strings = C.shift j v.strings :=
  ⟨j • v, rfl, Scene.Framed.strings_smul ..⟩

lemma exists_motet [MintRaw l] {c : Census} (hc : c.Sewing) (hk : c.accept k)
    (hX : k.on X) (hw : ∀ Y : D.Rig, Walkup Y.farm)
    {ℓ} (h : Deal l D' b ℓ) (ss : Finset Bool) :
    ∃ (Y : D.Rig) (_ : X ≤ Y) (hY : k.on Y),
      ∃ u : Album Y.farm (Marks.single (g.y ()) ss) b, Motet k hY D' u := by
  obtain ⟨Y,hXY,hY,hℓ,hR⟩ := hc.sewn hk X hX ℓ h.first
  refine ⟨Y,hXY,hY,?_⟩
  let dye := k.dye Y hY
  have both (b : Bool) : D.Sewn Y (fun _ => b) ℓ (dye.strip (fun _ => b)) := by
    cases b
    · change D.Sewn Y g.base ℓ (dye.strip g.base)
      rw [Rise.Dye.strip_base]
      exact Diadem.sewn_base Y h.first hℓ
    · exact hR
  choose n hn hm using both
  obtain ⟨u,hu,htune,hh,hask⟩ := MintRaw.single (hw Y) ss h
    (a := g.y ()) (fun s => g.neutral () s) (fun s => n s) (fun s => hn s)
  refine ⟨u,hu,htune,hh,?_⟩
  intro z hz x y hy m t ht j
  let J (s : ↥ss) : (l.roster Unit).JAll := fun _ => j s
  choose v hv hv' using fun s : ↥ss => hm s z hz x y hy m t ht
  choose w he he' using fun s => move (v s) (J s)
  refine hu.mono (hask D.A.positive t w (fun s => by rw [he s]; exact hv' s) _ _) ?_
  intro _ _ _ _ _ played s P t ht hr hp
  refine Played.receives (q := g.quake z ()) (played s) ht hr ?_
  change Picks (g.quake z ()) P ((w s).strings ()) t
  rw [he' s, hv s]
  exact hp

set_option backward.isDefEq.respectTransparency.types false in
lemma Motet.calibrate {hX : k.on X}
    {u : Album X.farm (Marks.single (g.y ()) ss) b}
    (h : Motet k hX D' u)
    {ι : Type} [Fintype ι] (G : Garland (g.y ()) ss ι) (hg : G.Good p) (f : ι → ℝ) :
    Pie.tally u.horiz (G.hope p (G.full f)) =
      k.price X hX (∑ i, f i • g.ribbon (G.side i) ()
        (S.clock.span (S.clock.len (G.color i)))) := by
  let dye := k.dye X hX
  rw [Crochet.calibrate G hg (fun s => g.neutral () s)
    (fun s => dye.strip (fun _ => s)) u.horiz h.horiz f, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Rise.Dye.strip_def]
  have mask (b) (c : S.clock.Color) : g.strip (fun _ => b)
      ((g.width (fun _ => b)).symm (webWidth (g.neutral () b) c)) =
      g.ribbon b () (S.clock.span (S.clock.len c)) := by
    funext _ ⟨_,j⟩
    simp only [Rise.strip_apply,Rise.ribbon_apply,and_true]
    congr 1
    change S.clock.span _ (((g.y ()).arr b).panelEquiv _) = _
    exact congrArg _ (((g.y ()).arr b).panelEquiv.apply_symm_apply j)
  rw [mask]

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet
