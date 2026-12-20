module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.CutWord
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Binning

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Stage Real

variable {K : Type} [Field K]

/-- Resolution and grid parameters for the simplex construction. -/
structure Resolution where
  p : ℝ
  big : 32 ≤ p

namespace Resolution

variable (r : Resolution)

/-- Separation margin. -/
def gap := exp (-256*r.p)

/-- Radius for final slot slopes. -/
def radius := exp (10^7 * r.p)

/-- Label accuracy. -/
def eta := exp (-(10^9)*r.p)

lemma gap_pos : 0 < r.gap := exp_pos _
lemma eta_pos : 0 < r.eta := exp_pos _
lemma eta_small : r.eta ≤ r.gap := by lcash [r.big] unfold [eta,gap]
lemma gap_le : r.gap ≤ 1 := by lcash [r.big] unfold [gap]
lemma radius_big : 100 ≤ r.radius := by lcash [r.big] unfold [radius]

def coarse : Mesh := ⟨r.gap, exp (256*r.p), r.gap_pos, by lcash [r.big] unfold [gap]⟩
def fine : Mesh := ⟨r.eta, r.radius, r.eta_pos, by lcash [r.big] unfold [eta,radius]⟩
def out : Mesh := ⟨r.eta, 8*r.radius, r.eta_pos, by lcash [r.big] unfold [eta,radius]⟩

lemma room : 3*r.coarse.rad + 4 ≤ r.radius := by
  change 3*exp (256*r.p) + _ ≤ _
  have a : 1 ≤ exp (256*r.p) := by lcash [r.big]
  have b : 8*exp (256*r.p) ≤ r.radius := by lcash [r.big] unfold [radius]
  cash

lemma coarse_size : Fintype.card r.coarse.I ≤ exp (600*r.p) := by
  refine r.coarse.short.trans ?_
  dsimp only [coarse]
  lcash [r.big] unfold [gap]

lemma fine_size : Fintype.card r.fine.I ≤ exp (10^10*r.p) := by
  refine r.fine.short.trans ?_
  dsimp only [fine]
  lcash [r.big] unfold [radius, eta]

lemma out_size : Fintype.card r.out.I ≤ exp (10^10*r.p) := by
  refine r.out.short.trans ?_
  dsimp only [out]
  lcash [r.big] unfold [radius, eta]

variable {R : Stage K}

/-- A bound after projection, on positive slices. -/
def After (f : R.A → R.A) (l : Line) (a : ℝ) (x : R.A) :=
  ∀ p : R.Point, R.Mark l (a*p.r) (f (p.e x))

def Small (axis : Axis) (f : R.A → R.A) (x : R.A) :=
  ∀ m : Line, m.axis = axis → After f m (-r.radius) x

structure Prepared (axis : Axis) (x : R.A) : Prop where
  first : R.Bounded (Line.base axis) r.coarse.rad x
  bin k : r.Small axis (R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) x
  sign (l : Line) : l.axis = axis →
    After (R.high l 0) l (2*r.gap) x ∧ r.Small axis (R.high l 0) x

variable {r} {f : R.A → R.A} {l : Line} {a : ℝ} {x y : R.A} {axis : Axis}

lemma after_iff (h : R.Matches f x y) : After f l a x ↔ R.Slope l a y := by
  unfold After Slope; exact forall_congr' fun p => by rw [h p]

lemma Small.bound (g : r.Small axis f x) (h : R.Matches f x y) (hl : l.axis = axis) :
    R.Bounded l r.radius y :=
  ⟨(after_iff h).mp (g _ hl), (after_iff h).mp (g (-l) hl)⟩

lemma After.keep (g : After f l a x) {u : Cuts} {i}
    (h : R.Matches (u.act R) x y) (hu : u.Over i) (hi : l.axis ≠ i)
    (e : Function.Commute f (u.act R)) :
    After f l a y := by
  intro p
  rw [h p,e _]
  exact hu.mark hi (g p)

lemma Prepared.take (g : r.Prepared axis x) {u : Cuts} {i}
    (h : R.Matches (u.act R) x y) (hu : u.Over i) (hi : axis ≠ i) :
    r.Prepared axis y where
  first :=
    ⟨fun p => by rw [h p]; exact hu.mark hi (g.first.lo p),
     fun p => by rw [h p]; exact hu.mark hi (g.first.hi p)⟩
  bin k m hm := (g.bin k m hm).keep h hu (hm ▸ hi) (hu.comm_box hi _ _)
  sign l hl :=
    let e := hu.comm (R := R) (l := l) (hl ▸ hi) 0
    ⟨(g.sign l hl).1.keep h hu (hl ▸ hi) e,
     fun m hm => ((g.sign l hl).2 m hm).keep h hu (hm ▸ hi) e⟩

end Resolution

namespace Game

open Resolution

private lemma lines {G : Game K} {P : Line → G.Scope → Prop} {g}
    (h : ∀ l, G.Get g (P l)) :
    G.Get (g-8) (fun U => ∀ l, P l U) := by
  let := Fintype.ofFinite Line
  refine Get.batch h _ ?_
  have n := Fintype.card_le_of_injective (fun l : Line => (l.axis,l.fst,l.snd))
    (by rintro ⟨i,r,s,h⟩ ⟨j,t,u,f⟩ e; cases e; rfl)
  simp only [Axis,Fintype.card_prod,Fintype.card_fin] at n
  lcash

variable (G : Game K) [G.Live] {r : Resolution} {x : G.Signal}

private lemma bound (hx : Integer (100000*r.p) x) :
    G.Get (50000*r.p) (fun U => ∀ w ∈ U, ∀ l, w.Slope l (-r.radius) x) := by
  have hr := r.big
  refine (lines (Live.compact (by cash) hx)).use (by cash) ?_
  exact fun _ h w hw l => (h l w hw).lower (by lcash unfold [radius])

private lemma sign (hx : Integer r.p x) (axis) (l : Line) :
    G.Get (3*r.p) (fun U => ∀ w ∈ U,
      After (w.R.high l 0) l (2*r.gap) (w.e x) ∧ r.Small axis (w.R.high l 0) (w.e x)) := by
  have hr := r.big
  refine (G.scatter (show 1 ≤ 4*r.p by cash) (hx.mono (by cash)) l).bind (by cash) ?_
  rintro U ⟨y,_,hy,h⟩

  refine (G.bound (r := r) ((hy false).mono (by cash))).use (by cash) ?_
  intro V g sub w hw
  obtain ⟨e,s⟩ := h w (sub hw) false
  exact ⟨(after_iff e).mpr (s.lower (by lcash unfold [gap])),
    fun m _ => (after_iff e).mpr (g w hw m)⟩

private lemma cell (hx : Integer r.p x) (axis) (k : r.coarse.I) :
    G.Get (900*r.p) (fun U => ∀ w ∈ U, r.Small axis
      (w.R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) (w.e x)) := by
  have hr := r.big
  have h := G.take_int (show 1 ≤ 1000*r.p by cash) (hx.mono (by cash)) (Line.base axis)
  refine (h (r.coarse.label k)).bind (by cash) ?_
  rintro U ⟨y,hy,f⟩
  refine (h (r.coarse.right k)).bind (by cash) ?_
  rintro V ⟨z,hz,g⟩
  refine (G.bound (r := r) ((hy.sub hz).mono (by cash))).use (by cash) ?_
  intro W t sv su w hw m _
  have b := t w hw m
  rw [Watch.Slope, map_sub] at b
  exact (after_iff ((f w (su hw)).diff (g w (sv hw)))).mpr b

/-- Dry preparation for separation that persists independently
of the later width and binning scale. -/
theorem prepare (hx : Integer r.p x) (axis) :
    G.Get (2*r.p) (fun U => ∀ w ∈ U, r.Prepared axis (w.e x)) := by
  have hr := r.big
  have f := lines (Live.compact (G := G) (show 1 ≤ 4*r.p by cash) (hx.mono (by cash)))
  have s := lines (G.sign hx axis)
  have c := Get.batch (G.cell hx axis) (10*r.p) (by lcash [r.coarse_size])
  refine (((f.both s (c := 2*r.p+1) (by cash) (by cash))).both c le_rfl (by cash)).map ?_
  rintro U ⟨⟨first,sg⟩,bin⟩ w hw
  have e' : -r.coarse.rad ≤ -exp (32*(4*r.p)) := by dsimp [coarse]; lcash
  exact ⟨⟨(first _ w hw).lower e', (first _ w hw).lower e'⟩,
    fun k => bin k w hw, fun l _ => sg l w hw⟩

end Game
end OAI.NumberTheory.RankCircuits.Sharp
