module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Panel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Phase
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Finite shear estimates for the pad program
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage ZMod


section

variable {S : Static} {A B C D : Alphabet} {R : Rack}

lemma plus_lip (x y z w : R.Flag A) :
    dist (x+y) (z+w) ≤ dist x z + dist y w := by
  simpa only [Score2.coneAdd_eq] using dist_coneAdd_le x y z w

lemma plus_lip_pair (x z y : R.Flag A) :
    dist (x+y) (z+y) ≤ dist x z :=
  (plus_lip ..).trans_eq (by rw [dist_self, add_zero])

lemma run_pair_stack {f : Port A C} {g : Port B C} (e : f.Apart g)
    (x : R.Flag A) (y : R.Flag B) :
    R.run e.pair (stack x y) = R.run f x + R.run g y := by
  rw [stack, Rack.run_add, ← Rack.run_trans, ← Rack.run_trans, e.left_pair, e.right_pair]

lemma run_prod_stack (f : Port A C) (g : Port B D)
    (x : R.Flag A) (y : R.Flag B) :
    R.run (f.prod g) (stack x y) = stack (R.run f x) (R.run g y) := by
  rw [stack, Rack.run_add, ← Rack.run_trans, ← Rack.run_trans, Port.left_prod, Port.right_prod,
    Rack.run_trans, Rack.run_trans]; rfl

lemma play_stack (X : Screen S) (x : S.Flag A) (y : S.Flag B) :
    X.play (stack x y) = stack (X.play x) (X.play y) := by
  rw [stack, X.play_add, X.play_run, X.play_run]; rfl

lemma stack_play_add (X : Screen S) (x : S.Flag A) (u v : X.Flag B) :
    stack (X.play x) (u+v) =
      stack (X.play x) u + X.run (.right _ _) v := by
  let p := (Port.apart A B).symm
  have q (z : X.Flag B) :
      stack (X.play x) z = X.run p.pair (X.adjoin z x) := by
    rw [X.run_adjoin, stack, comm]
  rw [q, q, X.adjoin_add_left, Rack.run_add, ← Rack.run_trans, p.left_pair]

variable {K : Sky} {F : Surface K S} {X : Shape K}

lemma paint_stack (h : F.SlotLaw) (p : Pixel X)
    (x : p.pane → S.Flag A) (y : p.pane → S.Flag B) :
    p.paint F (fun i => stack (x i) (y i)) =
      stack (p.paint F x) (p.paint F y) := by
  rw [stack, ← p.paint_run h, ← p.paint_run h, ← p.paint_add h]; rfl

private lemma diff_paint (h : F.SlotLaw) (p : Pixel X)
    (x : p.pane → S.Flag A) (f : Port A C) (g : Perm C) {r : ℝ}
    (e : ∀ i, dist (S.run f (x i)) (S.run (f.trans (pull g)) (x i)) ≤ r) :
    let z := (F.slot X).run f (p.paint F x)
    dist z (rename g z) ≤ r := by
  dsimp; rw [rename, ← Rack.run_trans, ← p.paint_run h, ← p.paint_run h]
  exact p.dist_paint_le h e

end

variable {M : Mission} {L : Stage M} {N K n : ℕ} [NeZero N] [NeZero n]
  {D : L.Sensor N} (P : Panel D)
  {b : Band} {F : ℝ}

namespace Panel

private lemma clutch_code (a : Tone D) (s : Side) (h : L.F.SlotLaw)
    (hd : D.Good K F n) (hb : FitsBand F b) (hp : P.Sized F) (i : Fin P.count) :
    let z := stack (P.button s b i) (P.bar a s b .code)
    dist z (rename (clutch _ _ _ (P.ℓ i)) z) ≤ K / √F := by
  let t := L.thermal (P.Letter i) (temp N)
  let x := fun j => stack (a.code s b j) t
  let pair := (Port.apart (P.Letter i) P.Box).symm.pre_left P.port
  have e :
      (L.slot s b).run pair.pair ((L.pix s b).paint L.F x) =
        stack (P.button s b i) (P.bar a s b .code) := by
    rw [paint_stack h _ (a.code s b) (fun _ => t), Pixel.paint_const _ h, run_pair_stack,
      Rack.run_trans, comm]; rfl
  dsimp; rw [← e]
  apply diff_paint h
  intro j
  apply (hd.localCode s hb a.t a.key j).2.shear _ (hp.cost i) _ _
    (fun d => cell N (toAddCircle d))
  · exact fun _ => ⟨rfl,rfl⟩
  · rintro ⟨d,w,z⟩
    have k : pair.pair.get (d,w,z) = ((w,cell N (toAddCircle z)),d) := rfl
    have l : (pair.pair.trans (pull (clutch D.W N P.m (P.ℓ i)))).get (d,w,z) =
        ((w,cell N (toAddCircle ((z : ZMod (N * P.m)) + tooth (N * P.m) d))),d) := rfl
    rw [l, k]; dsimp
    rw [map_add, tooth_angle ((hp.divides i).trans (dvd_mul_left _ _))]
    exact few_shear _ _

theorem clutch_pad (a : Tone D) (s : Side) (h : L.F.SlotLaw)
    (hd : D.Good K F n) (hb : FitsBand F b) (hp : P.Sized F) (i : Fin P.count) :
    let z := stack (P.button s b i) (P.pad a s b)
    dist z (rename (clutch _ _ _ (P.ℓ i)) z) ≤ K / √F := by
  let g := clutch D.W N P.m (P.ℓ i)
  let f := (Port.left D.W _).trans (Port.right (P.Letter i) P.Box)
  have c : Coasts f 1 g := fun _ _ => rfl
  let z := fun m => stack (P.button s b i) (P.bar a s b m)
  have step (r : Reed) :
      dist (z (.after r)) (rename g (z (.after r))) ≤
        dist (z r.before) (rename g (z r.before)) := by
    have e : z (.after r) =
        z r.before + (L.slot s b).run f (a.reed s b r) := by
      unfold z; rw [bar_after, button, stack_play_add, bar_reed, ← Rack.run_trans]
    rw [e, rename_add, c.fixed]
    exact plus_lip_pair ..
  exact (((step .warm).trans (step .cool)).trans (step .echo)).trans
    (P.clutch_code a s h hd hb hp i)

private lemma twin_reed (a : Tone D) (s : Side) (r : Reed)
    (g : Perm (D.W.prod D.W)) :
    let z := stack (P.bar a s b (.reed r)) (P.bar (.bass _) s b (.reed r))
    let y := stack (a.reed s b r) ((Tone.bass D).reed s b r)
    dist z (rename (twin _ _ _ g) z) = dist y (rename g y) := by
  dsimp
  rw [bar_reed, bar_reed, ← run_prod_stack]
  change dist ((L.slot s b).run (doublePort _ _ _) _)
    (rename _ ((L.slot s b).run (doublePort _ _ _) _)) = _
  rw [(twin_coasts _ _ _ _).renamed, Rack.dist_run]

/-- One gate for a tuned pair of tones, controlling the twin
movement of stacks leaf-by-leaf. -/
theorem twin_leaves (a : Tone D) (h : L.F.SlotLaw) (ht : a.Tuned K F b) :
    let z := fun m => stack (P.bar a .low b m) (P.bar (.bass _) .low b m)
    ∃ g : Perm (D.W.prod D.W),
      let cost := fun m => dist (z m) (rename (twin _ _ _ g) (z m))
      cost .code ≤ K / √F ∧ ∀ r, cost (.reed r) ≤ K / √F := by
  obtain ⟨t,key⟩ := a
  change t = false ∧ _ at ht
  obtain ⟨rfl,g,he,hc,hw,hq⟩ := ht
  dsimp
  refine ⟨g, ?_, ?_⟩
  · rw [bar, bar, Tone.note_code, Tone.note_code, ← run_prod_stack]
    unfold Tone.q Sensor.q
    rw [← paint_stack h]
    apply diff_paint h
    intro i
    apply hq
    · exact fun _ => ⟨rfl,rfl⟩
    · rintro ⟨⟨u,x⟩,v,y⟩
      let port := P.port.prod P.port
      have k : port.get ((u,x),v,y) =
          ((u,cell N (toAddCircle x)), (v,cell N (toAddCircle y))) := rfl
      have l :
          (port.trans (pull (twin _ _ _ g))).get ((u,x),v,y) =
            (((g (u,v)).1,cell N (toAddCircle x)),
             (g (u,v)).2,cell N (toAddCircle ((y : ZMod (N*P.m)) + x))) := rfl
      rw [l, k]; dsimp; rw [map_add]
      exact few_shear _ _
  · intro r
    have stat (c : L.S.Flag D.W) (hc : rename g (stack c c) = stack c c) :
        let x := (L.slot .low b).play c
        dist (stack x x) (rename g (stack x x)) ≤ K / √F := by
      dsimp; rw [← play_stack, rename, ← Screen.play_run, ← rename, hc, dist_self]; positivity
    rw [P.twin_reed]
    cases r
    · unfold Tone.reed
      rw [show L.atBand .low b = L.F.reduce _ from rfl, ← reduce_stack h,
        rename, ← Beam.flag_run]
      exact (reduce_dist h ..).trans he
    · exact stat _ hc
    · exact stat _ hw

end Panel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
