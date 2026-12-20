module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Selector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Stage Filter

variable {K : Type} [Field K] {R : Stage K}

namespace Knife

variable (d : Knife)

/-- Symmetric tie form. -/
def tie (N : ℕ) (p : R.Point) (x y : R.A) :=
  p.e (x*y) - d.select N p x y - d.select N p y x

/-- Localization of one leg. -/
def Near (r a : ℝ) := d.lo r ≤ a ∧ a ≤ d.hi r

lemma Near.pos {d : Knife} {r a} (h : d.Near r a) (hr : 0 < r) : 0 < a :=
  (d.lo_pos hr).trans_le h.1

/-- Tie identity on positive slices. -/
def Tied (x y z : R.A) :=
  ∀ᶠ n in atTop, ∀ p : R.Point, p.e z = d.tie n p x y

variable (N : ℕ) (p : R.Point) {x y z : R.A}

lemma symmetric (x y) : d.tie N p x y = d.tie N p y x := by
  rw [tie,tie,mul_comm x y,sub_right_comm]

lemma tie_form : R.Form (d.tie N p) :=
  ((Form.mul.post (.slice _)).minus (d.form N p)).minus (d.form N p).flip

lemma tie_rate (x y) : R.Rate p.r (d.tie N p x y) :=
  ⟨((p.loc.ge _).sub (d.rate N p _ _).ge).sub (d.rate N p _ _).ge,
   ((p.loc.le _).sub (d.rate N p _ _).le).sub (d.rate N p _ _).le⟩

variable {d N p}

lemma near (hd : d.t = 1/2) {a b}
    (hx : R.Rate a x) (hy : R.Rate b y) (e : a+b=p.r)
    (h : d.tie N p x y ≠ 0) : d.Near p.r a := by
  have mid : d.lo p.r + d.hi p.r = p.r := by cash unfold [lo,hi]
  constructor
  · by_contra! lt
    exact h (by rw [tie,d.zero N p hx lt,d.raw N p hy (by cash),mul_comm x y,sub_zero,sub_self])
  · by_contra! gt
    exact h (by rw [tie,d.raw N p hx gt,d.zero N p hy (by cash),sub_self,sub_zero])

variable {P Q V : R.Port}

lemma tie_port (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (h : ∀ u v : R.Point, u.r + v.r = p.r → d.Near p.r u.r → d.Near p.r v.r →
      V (d.tie N p (u.e x) (v.e y))) :
    V (d.tie N p x y) := by
  refine ((d.tie_form N p).double (d.tie_rate N p) hx hy).port ?_
  intro i j a b jn
  by_cases hz : d.tie N p (R.slice i x) (R.slice j y) = 0
  · rw [hz]; exact V.zero
  have ha := near hd (jn.left _) (jn.right _) jn.eq hz
  rw [symmetric] at hz
  have hb := near hd (jn.right _) (jn.left _) jn.flip.eq hz
  exact h ⟨i,a,ha.pos p.pos,jn.left⟩ ⟨j,b,hb.pos p.pos,jn.right⟩ jn.eq ha hb

lemma tie_on (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (hp : P.All) (hq : Q.All) (hv : V.All) (prod : P.Product Q V)
    (mx : P.On x) (my : Q.On y) : V (d.tie N p x y) :=
  tie_port hd hx hy (fun u v _ _ _ =>
    (d.tie_form N p).pass hp.hardy hq.hardy hv.hardy prod (mx u) (my v))

namespace Tied

lemma localize (h : d.Tied x y z) (hd : d.t = 1/2)
    (hx : R.Pos x) (hy : R.Pos y)
    (hv : V.All)
    (g : ∀ u v : R.Point, u.r + v.r = p.r → d.Near p.r u.r → d.Near p.r v.r →
      ∃ P Q : R.Port, P.All ∧ Q.All ∧ P.Product Q V ∧ P (u.e x) ∧ Q (v.e y)) :
    V (p.e z) := by
  obtain ⟨N,e⟩ := h.exists
  rw [e]
  refine tie_port hd hx hy (fun u v r a b => ?_)
  obtain ⟨P,Q,hp,hq,m,f,g⟩ := g u v r a b
  exact (d.tie_form N p).pass hp.hardy hq.hardy hv.hardy m f g

lemma on (h : d.Tied x y z) (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (hp : P.All) (hq : Q.All) (hv : V.All) (prod : P.Product Q V)
    (mx : P.On x) (my : Q.On y) : V.On z :=
  fun _ => h.localize hd hx hy hv (fun _ _ _ _ _ => ⟨P,Q,hp,hq,prod,mx _,my _⟩)

lemma ideal (h : d.Tied x y z) (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (hp : P.All) (hi : P.Ideal) (mx : P.On x) : P.On z :=
  h.on hd hx hy hp Port.top_all hp hi.product_top mx (fun _ => trivial)

lemma congr (h : d.Tied x y z) {x' y' z' : R.A} (h' : d.Tied x' y' z')
    (hd : d.t = 1/2) (hx : R.Pos x) (hy : R.Pos y)
    (hx' : R.Pos x') (hy' : R.Pos y')
    (hp : P.All) (hi : P.Ideal) (mx : P.On (x-x')) (my : P.On (y-y')) :
    P.On (z-z') := by
  obtain ⟨N,e,e'⟩ := (h.and h').exists
  intro p
  have a : P (d.tie N p (x-x') y) :=
    tie_on hd (hx.sub hx') hy hp Port.top_all hp hi.product_top mx (fun _ => trivial)
  have b : P (d.tie N p x' (y-y')) :=
    tie_on hd hx' (hy.sub hy') Port.top_all hp hp hi.product_top.symm (fun _ => trivial) my
  rw [(d.tie_form ..).sub1] at a
  rw [(d.tie_form ..).sub2] at b
  rw [map_sub,e,e', ← sub_add_sub_cancel _ (d.tie N p x' y)]
  exact a.add b

lemma scale (h : d.Tied x y z) (a b : K) :
    d.Tied (a • x) (b • y) ((a*b) • z) := by
  filter_upwards [h] with n e
  intro p
  rw [map_smul,e,(d.tie_form ..).smul1,(d.tie_form ..).smul2,smul_smul]

end Tied

/-! ## Diagonal -/

section

variable (hd : d.t = 1/2) (hp : P.All) (hq : Q.All)
         (prod : P.Product P Q) (twice : ∀ x, Q x → V (x+x))

include hd hp hq prod twice in
private lemma split_diag
    (hx : R.Pos x) (mx : P.On x)
    (h : V (d.tie N p x x)) {c : ℝ} (hc : c ≠ 0) :
    V (d.tie N p (R.below c x) (R.below c x)) ∧
    V (d.tie N p (R.above c x) (R.above c x)) := by
  let u := R.below c x
  let v := R.above c x
  have e : u+v=x := R.split hc x
  have quv : Q (d.tie N p u v) := by
    apply tie_on hd (hx.below hc) (hx.above hc) hp hp hq prod
    · intro s
      change P (R.slice s.i (R.below c x))
      rw [R.slice_below s.i hc x]
      exact (mx s).below hc
    · intro s
      change P (R.slice s.i (R.above c x))
      rw [R.slice_above s.i hc x]
      exact (mx s).above hc
  have m := d.tie_form N p
  have sum : V (d.tie N p u u + d.tie N p v v) := by
    rw [← e,m.add1,m.add2,m.add2,d.symmetric N p v u] at h
    have := h.sub (twice _ quv)
    convert this using 1
    abel
  have lu : R.Lt (c+c) (d.tie N p u u) :=
    m.pass lt_all.hardy lt_all.hardy lt_all.hardy
      (lt_prod hc hc) (R.below_lt _ _) (R.below_lt _ _)
  have gv : R.Gt (c+c) (d.tie N p v v) :=
    m.pass gt_all.hardy gt_all.hardy gt_all.hardy
      (gt_prod hc hc) (R.above_gt _ _) (R.above_gt _ _)
  have ne : c+c ≠ 0 := by cash
  have uok := sum.below ne
  have vok := sum.above ne
  rw [map_add,lu.below_eq ne,gv.below_zero ne,add_zero] at uok
  rw [map_add,lu.above_zero ne,gv.above_eq ne,zero_add] at vok
  exact ⟨uok,vok⟩

include hd hp hq prod twice in
/-- Diagonal tie detects the next layer. -/
theorem diagonal {W : R.Port}
    (strict : ∀ x, P x → V (x^2) → W x)
    (hx : R.Pos x) (mx : P.On x) (t : d.Tied x x z) (hz : V.On z) :
    W.On x := by
  obtain ⟨N,e⟩ := t.exists
  apply W.on_of_slab
  intro a b ha hab
  have hb := ha.trans hab
  let y := R.slab a b x
  have py : P y := mx.slab ha hb
  have sqon (p : R.Point) : V (p.e (y*y)) := by
    have got : V (d.tie N p y y) := by
      have bb := (split_diag hd hp hq prod twice hx mx (e p ▸ hz p) hb.ne').1
      exact (split_diag hd hp hq prod twice (hx.below hb.ne')
        (by
          intro s
          unfold Point.e
          rw [R.slice_below s.i hb.ne' x]
          exact (mx s).below hb.ne') bb ha.ne').2
    have sel := (d.form N p).pass hp.hardy hp.hardy hq.hardy prod py py
    rw [tie,sub_sub] at got
    simpa only [sub_add_cancel] using got.add (twice _ sel)
  have lo : R.Ge a y := (R.slab_gt _ _ _).ge ha.ne'
  have hi : R.Le b y := (R.slab_lt ha.ne' _ _).le hb.ne'
  apply strict _ py
  rw [sq]
  apply V.of_slice
  intro i
  by_cases g : R.slice i (y*y) = 0
  · rw [g]; exact V.zero
  obtain ⟨r,l,_,hr⟩ := bounded_slice ((ge_prod lo lo).slice i) ((le_prod hi hi).slice i) g
  exact sqon ⟨i,r,(add_pos ha ha).trans_le l,hr⟩

end

end Knife

namespace Game

open Real Encoder

variable (G : Game K) [G.Live] {z : Zoom K} {C g a b : ℝ} {x y : G.Signal}

theorem tie (hf : Fuel z C) {d : Knife} (hg : 32 ≤ g)
    (hd : exp (-g) ≤ d.eta) (hx : Width z a x) (hy : Width z b y) :
    G.Get g (fun U =>
      ∃ v, Width z (a+b+2*C*g) v ∧ ∀ w ∈ U, d.Tied (w.e x) (w.e y) (w.e v)) := by
  have hg' : 32 ≤ g+1 := by cash
  have hd' : exp (-(g+1)) ≤ d.eta :=
    (exp_le_exp.mpr (by cash : -(g+1) ≤ -g)).trans hd
  refine ((G.selector hf hg' hd' hx hy).both
    (G.selector hf hg' hd' hy hx) le_rfl le_rfl).map ?_
  rintro U ⟨⟨u,wu,cu⟩,⟨v,wv,cv⟩⟩
  have := hf.big
  refine ⟨x*y-u-v, ?_, ?_⟩
  · exact ((((hx.mul hy).mono (by cash)).sub wu).sub (wv.mono (by cash))).mono (by cash)
  intro w hw
  filter_upwards [cu w hw,cv w hw] with N e f
  intro p
  simp only [map_sub,map_mul,e,f,Knife.tie]

end Game
end OAI.NumberTheory.RankCircuits.Sharp
