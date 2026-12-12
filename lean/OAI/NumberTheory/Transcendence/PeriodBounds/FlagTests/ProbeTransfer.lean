module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.MeanDeficits
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Displacement
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# CutCalibration probes

Adapts Conjecture.Template.Repeat.Train etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Circuit ShiftedLattice

variable {ι : Type}

section
variable {m : ValuedScale ι} {X Y : Safe m} {x x' : Track X} {y y' : Track Y}

lemma Matched.prod (h : Matched x x') (k : Matched y y') :
    Matched (x.prod y) (x'.prod y') where
  left i := (h.left i).prod (k.left i)
  right i := (h.right i).prod (k.right i)
  colors_eq i :=
    funext fun _ => (color_prod ..).trans
      ((congrArg₂ _ (congrFun (h.colors_eq i) _) (congrFun (k.colors_eq i) _)).trans
        (color_prod ..).symm)

lemma Matched.relabel_right (h : Matched x x') (e : ∀ i, X i ≃ X i) :
    Matched x (x'.relabel e) :=
  ⟨h.left,fun i => (h.right i).rows _,h.colors_eq⟩

namespace Screen
variable [OperatorBounds] {s : Screen m}

lemma Link.call_eq {g} (h : s.Link x y g) (k : s.Link x' y' g)
    (a : s.InFrame x) (b : s.InFrame x') :
    call (s.view y) (s.view y') = call (s.view x) (s.view x') := by
  rw [h.view a,k.view b]
  exact Twist.call_enter ..

lemma InFrame.call_left (h : s.InFrame x) (k : s.InFrame y) (l : s.InFrame y') :
    ShiftedLattice.call (s.view (x.prod y)) (s.view (x.prod y')) = ShiftedLattice.call (s.view y) (s.view y') :=
  ((s.link_swap ..).call_eq (s.link_swap ..) (k.prod h) (l.prod h)).trans
    (k.call_prod l h)

end Screen
end

namespace Scope
open ExactCosts Arith Screen GHZ.Apartment

variable {D : ι → Tensor.Flat.Profile} {v : RPlace} (w : Scope ι D v)
variable [ColdSwitchLaws] {X Y : Safe w.mood}

def probe (h : X.Warm) (c : Color X) (x y : ℝ) : w.Ray X :=
  ⟨Deck.solo X c (x,y),Track.lit_signed X c h.allows _ _ _ _,
    w.snow.icy.tentGeometryLaws.gem_solo h c (x,y)⟩

def rod (h : X.Warm) (x : ℝ) : w.Ray X :=
  ⟨Track.wireAt X x,Track.lit_wire X _ _,w.snow.icy.tentGeometryLaws.gem_wire h x⟩

lemma matched_rod (h : X.Warm) (x : ℝ) : Matched (w.rod h x).t (w.rod h x).t :=
  ⟨fun _ => Labelled.wire ..,fun _ => Labelled.wire ..,fun _ => rfl⟩

lemma rod_d (h : X.Warm) (c : Color X) (x y : ℝ) :
    dist (w.probe h c x y).ice (w.rod h x).ice ^ 2 = X.rate / 2 * (y-x)^2 := by
  change dist ((w.n.screen.camp X c).single (x,y)) (w.n.screen.view (Track.wireAt X x)) ^ 2 = _
  rw [← single_diag c, w.snow.shiny.single_iso h, Tent.area_d]
  simp

namespace Ray
variable {w}

def prod (x : w.Ray X) (y : w.Ray Y) : w.Ray (X ◇ Y) :=
  ⟨x.t.prod y.t, x.lit.prod y.lit, x.gem.prod y.gem⟩

def send (x : w.Ray X) (e : ∀ i, X i ≃ Y i) : w.Ray Y :=
  ⟨x.t.relabel e, x.lit.relabel e, x.gem.link (w.n.screen.link_relabel ..)⟩

lemma sq_prod (x x' : w.Ray X) (y y' : w.Ray Y) :
    dist (x.prod y).ice (x'.prod y').ice ^ 2 =
      dist x.ice x'.ice ^ 2 + dist y.ice y'.ice ^ 2 :=
  x.gem.dist_prod_sq x'.gem y.gem y'.gem

lemma dist_to (x x' : w.Ray X) (e : ∀ i, X i ≃ Y i) :
    dist (x.send e).ice (x'.send e).ice = dist x.ice x'.ice :=
  x.gem.dist_relabel x'.gem e

abbrev cell (x : w.Ray X) := w.n.screen.cell x.t

lemma ice_eq (x y : w.Ray X) (h : x.cell = y.cell) : x.ice = y.ice :=
  x.gem.sharp.point.symm.trans ((congrArg _ h).trans y.gem.sharp.point)

lemma cell_prod (x : w.Ray X) (y : w.Ray Y) : (x.prod y).cell = x.cell ⊠ y.cell :=
  (x.gem.sharp.cell_prod y.gem.sharp).symm

lemma cell_to (x : w.Ray X) (e : ∀ i, X i ≃ Y i) :
    (x.send e).cell = run (w.n.screen.rename e) x.cell :=
  (w.n.screen.link_relabel ..).cell x.gem.sharp

lemma frame [Slate] (x : w.Ray X) (q : w.Read) : (live (w.oven q)).InFrame x.t :=
  (w.pair q).live_frame x.frost

end Ray

section
variable [Slate]

lemma loss_eq (s : ℝ) {x x' : w.Ray X} {y y' : w.Ray Y}
    (c : call x.ice x'.ice = call y.ice y'.ice)
    (h : ∀ q, call (x.fire q) (x'.fire q) = call (y.fire q) (y'.fire q)) :
    w.loss x x' s = w.loss y y' s :=
  (w.returns x x' s).eq (w.returns y y' s) fun q => by rw [deficit,deficit,c,h]

lemma loss_left (x : w.Ray X) (y y' : w.Ray Y) (s : ℝ) :
    w.loss (x.prod y) (x.prod y') s = w.loss y y' s :=
  loss_eq w s
    (x.gem.frame.call_left y.gem.frame y'.gem.frame)
    (fun q => ((x.frame q).call_left (y.frame q) (y'.frame q)))

lemma loss_right (x x' : w.Ray X) (y : w.Ray Y) (s : ℝ) :
    w.loss (x.prod y) (x'.prod y) s = w.loss x x' s :=
  loss_eq w s
    (x.gem.frame.call_prod x'.gem.frame y.gem.frame)
    (fun q => ((x.frame q).call_prod (x'.frame q) (y.frame q)))

lemma loss_to (x x' : w.Ray X) (e : ∀ i, X i ≃ Y i) (s : ℝ) :
    w.loss (x.send e) (x'.send e) s = w.loss x x' s :=
  loss_eq w s
    ((link_relabel _ _ e).call_eq (link_relabel ..) x.gem.frame x'.gem.frame)
    (fun q => ((link_relabel _ _ e).call_eq (link_relabel ..) (x.frame q) (x'.frame q)))

end

open scoped unitInterval
open CAT
variable {w}

def Part (x y z : w.Ray X) (u : I) : Prop :=
  y.ice = chord x.ice z.ice u

namespace Part

variable {x y z : w.Ray X} {u : I}

lemma move (h : Part x y z u) (f : w.Ray X → w.Ray Y)
    (hf : ∀ a b, dist (f a).ice (f b).ice = dist a.ice b.ice) :
    Part (f x) (f y) (f z) u := by
  apply eq_chord
  · rw [hf,hf,h,dist_chord_left]
  · rw [hf,hf,h,dist_chord_right]

lemma left (h : Part x y z u) (a : w.Ray Y) :
    Part (a.prod x) (a.prod y) (a.prod z) u :=
  h.move (a.prod ·) fun p q => a.gem.frame.dist_left p.gem.frame q.gem.frame

lemma right (h : Part x y z u) (a : w.Ray Y) :
    Part (x.prod a) (y.prod a) (z.prod a) u :=
  h.move (·.prod a) fun p q => p.gem.frame.dist_prod q.gem.frame a.gem.frame

lemma send (h : Part x y z u) (e : ∀ i, X i ≃ Y i) :
    Part (x.send e) (y.send e) (z.send e) u :=
  h.move (·.send e) fun _ _ => Ray.dist_to ..

end Part

def reassocRegisters (X Y : Safe w.mood) (i) : ((X ◇ X) ◇ Y) i ≃ (X ◇ (X ◇ Y)) i :=
  Equiv.prodAssoc ..

def swivel (c : Color X) (Y : Safe w.mood) (i) : Equiv.Perm ((X ◇ (X ◇ Y)) i) :=
  (((reassocRegisters X Y i).symm.trans ((skew (c i)).prodCongr (.refl _))).trans
    (reassocRegisters X Y i))

lemma associate (x y : w.Ray X) (z : w.Ray Y) :
    (((x.prod y).prod z).send (reassocRegisters X Y)).ice = (x.prod (y.prod z)).ice := by
  apply Ray.ice_eq
  rw [Ray.cell_to,Ray.cell_prod,Ray.cell_prod,Ray.cell_prod,Ray.cell_prod]
  exact run_assoc x.cell y.cell z.cell

lemma swivel_ice (x y : w.Ray X) (z : w.Ray Y) (c : Color X) :
    ((x.prod (y.prod z)).send (swivel c Y)).ice =
      ((((x.prod y).send (fun i => skew (c i))).prod z).send (reassocRegisters X Y)).ice := by
  apply Ray.ice_eq
  simp only [Ray.cell_to,Ray.cell_prod]
  let U := w.n.screen.row X
  let V := w.n.screen.row Y
  let g : U ◇ U ⇝ U ◇ U := w.n.screen.rename (X := X ◇ X) (Y := X ◇ X) (fun i => skew (c i))
  let f : U ◇ (U ◇ V) ⇝ U ◇ (U ◇ V) := w.n.screen.rename (swivel c Y)
  have e : f = (invG assocG ⨟ g ⨷ (idG : V ⇝ _) ⨟ assocG) := by
    simp only [g, f, rename, AdmissibleGate.PermTrace.perm_assocG, AdmissibleGate.PermTrace.perm_invG,
      AdmissibleGate.PermTrace.perm_idG, AdmissibleGate.PermTrace.perm_par, AdmissibleGate.PermTrace.perm_seq]
    rfl
  change run f _ = _
  rw [← run_assoc x.cell y.cell z.cell, e, run_seq, run_seq, run_inv, run_par, run_id]
  rfl

lemma pass_baton (hx : X.Warm) (c : Color X) (b t : ℝ) {d : ℝ} (hd : 0 ≤ d) (z : w.Ray Y) :
    let p := w.probe hx c b t
    let q := w.probe hx c b (t+d)
    let r := w.probe hx c (b+d) (t+d)
    let s := w.probe hx c (b+d) (t+d+d)
    ((q.prod (r.prod z)).send (swivel c Y)).ice = (q.prod (r.prod z)).ice ∧
    Part (p.prod (r.prod z)) (q.prod (r.prod z))
      ((q.prod (s.prod z)).send (swivel c Y)) halfTime := by
  intro p q r s
  let v (u : ℝ) : Four := ((b,u),(b+d,t+d))
  let a := v t
  let m := v (t+d)
  let e := v (t+d+d)
  have h (u) : v u ∈ domain := le_add_of_nonneg_right hd
  have l : a.1.2 ≤ a.2.2 := le_add_of_nonneg_right hd
  have g : e.2.2 ≤ e.1.2 := le_add_of_nonneg_right hd
  have w0 : m.1.2 ≤ m.2.2 := le_rfl

  have f := w.snow.icy.tentGeometryLaws
  have k := (f.cold hx c).roof (h _) (h _) l g halfTime
  have em : blend a e halfTime = m := by
    ext <;> simp [blend,a,e,m,v] <;> ring
  rw [em,(f.pitch hx c).west' l,f.east hx c (h _) g] at k

  let y := q.prod r
  let y' : w.Ray (X ◇ X) := y.send (fun i => skew (c i))
  let tail : w.Ray (X ◇ X) := (q.prod s).send (fun i => skew (c i))
  have west : Part (p.prod r) y tail halfTime := ((f.pitch hx c).west' w0).symm.trans k
  have east : Part (p.prod r) y' tail halfTime :=
    (f.east hx c (x := m) (h _) le_rfl).symm.trans k
  have h1 := (west.right z).send (reassocRegisters X Y)
  have h2 := (east.right z).send (reassocRegisters X Y)
  dsimp only [Part,y',y,tail] at h1 h2
  rw [associate,associate,← swivel_ice] at h1
  rw [← swivel_ice,associate,← swivel_ice] at h2
  exact ⟨h2.trans h1.symm, h1⟩

open Filter GHZ.Repeat

variable [Slate] (w)
variable (hx : X.Warm) (c : Color X)

/-- Vertical stationarity input. -/
def Steady : Prop :=
  ∀ x y z g r, w.loss (w.probe hx c (x+g) (y+g)) (w.probe hx c (x+g) (z+g)) r =
    w.loss (w.probe hx c x y) (w.probe hx c x z) r

-- Repeating the step n+1 times.
lemma train (h : w.Steady hx c) (x y : ℝ) {g : ℝ} (hg : 0 ≤ g) (r : ℝ) (n : ℕ) :
    let a := w.probe hx c x y
    let d := w.probe hx c x (y+g)
    ∃ (Y : Safe w.mood) (z : w.Ray Y) (q p' q' : w.Ray (X ◇ Y)),
      (X ◇ Y).HasRate ((n+1:ℝ)*X.rate) ∧
      Part (a.prod z) (d.prod z) q (part n) ∧
      (n+1:ℝ)*w.loss a d r ≤ w.loss (a.prod z) q ((n+1:ℝ)*r) ∧
      Matched p'.t q'.t ∧
      dist (a.prod z).ice p'.ice ^ 2 = (n+1:ℝ)*(X.rate/2 * (y-x)^2) ∧
      dist q.ice q'.ice ^ 2 = (n+1:ℝ)*(X.rate/2 * (y+g-x)^2) := by
  induction n generalizing x y with
  | zero =>
    intro a d
    let z := w.rod Safe.warm_unit 0
    let f := (w.rod hx x).prod z
    refine ⟨_, z, d.prod z, f, f, ?_, ?_, ?_,
      (w.matched_rod hx x).prod (w.matched_rod Safe.warm_unit 0), ?_, ?_⟩
    · simpa using hx.hasRate.pair Safe.hasRate_unit
    · rw [Part, show part 0 = 1 by ext; norm_num [part], chord_one]
    · rw [loss_right]; simp
    all_goals rw [Ray.sq_prod, rod_d]; simp
  | succ n ih =>
    obtain ⟨Y,z,u,p',q',hr,hd,hl,hs,hp,hq⟩ := ih (x+g) (y+g)
    intro a d
    let f := w.rod hx x
    let p := (w.probe hx c (x+g) (y+g)).prod z
    let e := swivel c Y
    let N := (n.succ+1:ℝ)
    let q := (d.prod u).send e
    obtain ⟨ht,hmid⟩ := pass_baton hx c x y hg z

    have hlink : Part (a.prod p) (d.prod p) q (part (n+1)) := by
      refine link n hmid ?_
      have k := (hd.left d).send e
      unfold Part at k
      rwa [ht] at k

    refine ⟨_,p,q,f.prod p',(f.prod q').send e,?_,hlink,?_,
      ((w.matched_rod hx x).prod hs).relabel_right e,?_,?_⟩
    · rw [show (n.succ+1:ℝ)*X.rate = X.rate + (n+1:ℝ)*X.rate by push_cast; ring]
      exact hx.hasRate.pair hr
    · have hsc : (part (n+1):ℝ)*(N*r) = r :=
        inv_mul_cancel_left₀ (show N ≠ 0 from by unfold N; positivity) _
      have hrem : (1-(part (n+1):ℝ))*(N*r) = (n+1:ℝ)*r := by
        rw [sub_mul,hsc]
        unfold N
        push_cast
        ring
      have eq (s) : w.loss (d.prod p) q s = w.loss p u s :=
        calc
          _ = w.loss ((d.prod p).send e) ((d.prod u).send e) s := w.loss_congr ht.symm rfl s
          _ = _ := by rw [loss_to,loss_left]
      refine le_trans ?_ (w.loss_chain hlink (N*r))
      rw [hsc,hrem,eq,loss_right]
      rw [h] at hl
      refine le_trans ?_ (add_le_add le_rfl hl)
      push_cast
      exact le_of_eq (by ring)
    · rw [Ray.sq_prod,hp,rod_d]
      push_cast
      ring
    · rw [Ray.dist_to,Ray.sq_prod,hq,rod_d]
      push_cast
      ring

lemma no_loss (bridge : w.Bridge) (h : w.Steady hx c) (x y : ℝ) {g : ℝ} (hg : 0 ≤ g) (r : ℝ) :
    w.loss (w.probe hx c x y) (w.probe hx c x (y+g)) r = 0 := by
  refine le_antisymm ?_ (w.loss_nonneg ..)
  by_contra! pos
  obtain ⟨k,hk⟩ := bridge
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n+1:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := ((ht.atTop_mul_const pos).eventually (eventually_gt_atTop (
    k*Real.sqrt X.rate +
    2 * (Real.sqrt (X.rate/2 * (y-x)^2) + Real.sqrt (X.rate/2 * (y+g-x)^2))))).exists
  obtain ⟨Y,z,q,p',q',hr,-,hl,hs,hp,hq⟩ := w.train hx c h x y hg r n
  have H := hl.trans ((w.loss_bound _ q p' q' _).trans (add_le_add (hk hr hs _) le_rfl))
  have nn : 0 < (n+1:ℝ) := by positivity
  have cost {d e : ℝ} (he : d ^ 2 = (n+1:ℝ)*e) (hd : 0 ≤ d) :
      d = Real.sqrt (n+1:ℝ) * Real.sqrt e := by
    rw [← Real.sqrt_mul nn.le, ← he, Real.sqrt_sq hd]
  rw [cost hp dist_nonneg, cost hq dist_nonneg, Real.sqrt_mul nn.le] at H
  have hc := mul_lt_mul_of_pos_left hn (Real.sqrt_pos.mpr nn)
  rw [← mul_assoc _ _ (w.loss ..), ← sq, Real.sq_sqrt nn.le] at hc
  exact (hc.trans_le H).ne (by ring)

lemma no_loss' (bridge : w.Bridge) (h : w.Steady hx c) (x y y' r : ℝ) :
    w.loss (w.probe hx c x y) (w.probe hx c x y') r = 0 := by
  rcases le_total y y' with a | a
  · simpa using w.no_loss hx c bridge h x y (sub_nonneg.mpr a) r
  · rw [loss_reflect]
    simpa using w.no_loss hx c bridge h x y' (sub_nonneg.mpr a) (-r)

end Scope
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
