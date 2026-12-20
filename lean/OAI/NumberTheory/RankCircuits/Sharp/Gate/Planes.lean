module

public import OAI.NumberTheory.RankCircuits.Sharp.Tripods
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum Set Scene
open scoped RealInnerProductSpace

variable {S : Scene} {F G : Frame S} {K : Type} {A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Normal direction for a halfspace. -/
structure Normal (S : Scene) where
  f : Frame S
  v : f.M
  ne : v ≠ 0

namespace Normal

instance : Neg (Normal S) := ⟨fun n => ⟨_, -n.v, neg_ne_zero.mpr n.ne⟩⟩
lemma neg_def (n : Normal S) : -n = ⟨_, -n.v, neg_ne_zero.mpr n.ne⟩ := rfl

instance : InvolutiveNeg (Normal S) where
  neg_neg n := by simp [neg_def]

/-- Halfspace coordinate label. -/
def site (n : Normal S) := n.f.site n.v

/-- Agreement of both sites permits changing frames to take a cut. -/
def Same (n m : Normal S) := n.site = m.site ∧ (-n).site = (-m).site

lemma Same.symm {n m : Normal S} (h : Same n m) : Same m n :=
  ⟨h.1.symm,h.2.symm⟩

lemma Same.neg {n m : Normal S} (h : Same n m) : Same (-n) (-m) :=
  ⟨h.2, by simpa only [neg_neg] using h.1⟩

def horiz (F : Frame S) : Normal S :=
  ⟨F, F.H, fun e => one_ne_zero (α := ℝ) (congrArg (·.fst) e)⟩

lemma horiz_same (F G : Frame S) : Same (horiz F) (horiz G) := by
  constructor <;>
    simp [neg_def, site,horiz, Frame.site,Apt.site,Frame.H,up]



lemma inner_xy (r : ℝ) (x : F.E) (k : F.M) :
    ⟪xy r x, k⟫ = r * k.fst + ⟪x, k.snd⟫ := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]

lemma inner_horiz (k : F.M) : ⟪F.H, k⟫ = k.fst := by
  simpa only [one_mul,inner_zero_left,add_zero] using! inner_xy 1 0 k

variable (p : Action S K A)

def cut (n : Normal S) (p : Action S K A) (c : ℝ) := p.e n.f (half n.v c)

lemma valid (n : Normal S) {c : ℝ} (hc : c ≠ 0) :
    IsCut univ n.v c :=
  ⟨.univ,n.ne,fun _ => hc⟩

lemma split (n : Normal S) {c : ℝ} (hc : c ≠ 0) (x : A) :
    n.cut p c x + (-n).cut p (-c) x = x := by
  simpa only [univ_inter,p.univ] using! p.cut _ (n.valid hc) x

lemma Same.cut_eq {n m : Normal S} (h : Same n m) {c : ℝ} (hc : c ≠ 0) :
    n.cut p c = m.cut p c := by
  apply LinearMap.ext
  intro x
  simpa only [univ_inter] using!
    p.cross_eq (.cut .univ (n.valid hc) (m.valid hc) h.1 (fun _ => h.2)) x

lemma comm (n m : Normal S) (e : n.f = m.f) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    Function.Commute (n.cut p c) (m.cut p d) := by
  cases n; cases m; cases e
  intro x
  unfold cut
  rw [p.inter _ (isCell_half _ hc) (isCell_half _ hd),
    p.inter _ (isCell_half _ hd) (isCell_half _ hc), inter_comm]

end Normal

/-- Supported on a halfspace. -/
structure Below (n : Normal S) (p : Action S K A) (c : ℝ) (x : A) : Prop where
  ne : c ≠ 0
  eq : n.cut p c x = x

variable {p : Action S K A} {n m : Normal S} {c d : ℝ} {x y : A}

lemma Normal.below (n : Normal S) (p : Action S K A) (hc : c ≠ 0) (x : A) :
    Below n p c (n.cut p c x) :=
  ⟨hc,p.idempotent _ (isCell_half _ hc) x⟩

namespace Below


lemma map (h : Below n p c x) (f : A → A) (hf : Function.Commute (n.cut p c) f) :
    Below n p c (f x) :=
  ⟨h.ne, by rw [hf x,h.eq]⟩

lemma cross (h : Below n p c x) (e : n.site = m.site) : Below m p c x := by
  have t := Tandem.cut (both := false) .univ (n.valid h.ne) (m.valid h.ne) e (by simp)
  simp only [univ_inter] at t
  exact ⟨h.ne,p.cross t h.eq⟩

lemma mono (h : Below n p c x) (hc : c ≤ d) (hd : d ≠ 0) : Below n p d x := by
  refine ⟨hd,?_⟩
  rw [← h.eq]
  unfold Normal.cut
  rw [p.inter _ (isCell_half _ hd) (isCell_half _ h.ne),
    inter_eq_right.mpr ?_]
  exact fun _ a => lt_of_lt_of_le a hc

lemma zero_cut (h : Below n p c x) : (-n).cut p (-c) x = 0 := by
  simpa only [h.eq,add_eq_left] using n.split p h.ne x

lemma zero (h : Below n p c x) (h' : Below (-n) p d x) (e : c + d ≤ 0) : x = 0 :=
  (h'.mono (show d ≤ -c by cash) (neg_ne_zero.mpr h.ne)).eq.symm.trans h.zero_cut

lemma mul (h : Below n p c x) (g : Below n p d y) {b : ℝ} (hb : c+d ≤ b) (h0 : b ≠ 0) :
    Below n p b (x*y) := by
  refine ⟨h0,p.mul _ (isCell_half _ h.ne) (isCell_half _ g.ne) (isCell_half _ h0) ?_ h.eq g.eq⟩
  rintro _ ⟨k,hk,j,hj,rfl⟩
  simp only [mem_half,inner_add_right] at hk hj ⊢
  exact (add_lt_add hk hj).trans_le hb

/-- Change direction. -/
lemma mix {v w z : F.M} {hv : v ≠ 0} {hw : w ≠ 0} {hz : z ≠ 0}
    (h : Below ⟨F,v,hv⟩ p c x) (g : Below ⟨F,w,hw⟩ p d x) {b : ℝ} (hb : b ≠ 0)
    (hm : ∀ k, ⟪v,k⟫ < c → ⟪w,k⟫ < d → ⟪z,k⟫ < b) :
    Below ⟨F,z,hz⟩ p b x := by
  have h₁ := isCell_half v h.ne
  have h₂ := isCell_half w g.ne
  have e : p.e F (half v c ∩ half w d) x = x :=
    (p.inter F h₁ h₂ x).symm.trans ((congrArg _ g.eq).trans h.eq)
  refine ⟨hb, ?_⟩
  change p.e F (half z b) x = x
  rw [← e,p.inter F (isCell_half _ hb) (h₁.inter h₂),inter_eq_right.mpr ?_]
  exact fun k hk => hm k hk.1 hk.2

end Below

/-- Support below (nonstrict, closure sense). -/
def Ceiling (n : Normal S) (p : Action S K A) (c : ℝ) (x : A) :=
  ∀ ⦃d : ℝ⦄, c < d → d ≠ 0 → Below n p d x

lemma Below.closure (h : Below n p c x) : Ceiling n p c x :=
  fun _ hd => h.mono hd.le

lemma nonzero_between (h : c < d) : ∃ t, c < t ∧ t < d ∧ t ≠ 0 := by
  obtain ⟨t,ht,h'⟩ := exists_between h
  by_cases e : t = 0
  · obtain ⟨s,hs,hs'⟩ := exists_between h'
    exact ⟨s,ht.trans hs,hs',by cash⟩
  exact ⟨t,ht,h',e⟩

namespace Ceiling

lemma mono (h : Ceiling n p c x) (hc : c ≤ d) : Ceiling n p d x :=
  fun _ h' => h (hc.trans_lt h')

lemma zero (h : Ceiling n p c x) (g : Ceiling (-n) p d x) (e : c + d < 0) : x = 0 := by
  obtain ⟨t,h₁,h₂,ht⟩ := nonzero_between (show c < -d by cash)
  exact (h h₁ ht).zero (g (show d < -t by cash) (neg_ne_zero.mpr ht)) (by cash)

lemma one : Ceiling n p 0 1 :=
  fun _ hd hd0 => ⟨hd0,p.one _ (isCell_half _ hd0) (by rw [mem_half,inner_zero_right]; exact hd)⟩

lemma cross (h : Ceiling n p c x) (e : n.site = m.site) : Ceiling m p c x :=
  fun _ h' h0 => (h h' h0).cross e

lemma mul (h : Ceiling n p c x) (g : Ceiling n p d y) : Ceiling n p (c+d) (x*y) := by
  intro b hb hb'
  obtain ⟨t,ht,ht',h0⟩ := nonzero_between (show c < b - d by cash)
  obtain ⟨s,hs,hs',h0'⟩ := nonzero_between (show d < b - t by cash)
  exact (h ht h0).mul (g hs h0') (by cash) hb'

/-- Add a nonnegative multiple of another bound. -/
lemma mix {v w z : F.M} {hv : v ≠ 0} {hw : w ≠ 0} {hz : z ≠ 0}
    (h : Ceiling ⟨F,v,hv⟩ p c x) (g : Ceiling ⟨F,w,hw⟩ p d x)
    {t : ℝ} (ht : 0 ≤ t) (m : ∀ k, ⟪z,k⟫ = ⟪v,k⟫ + t*⟪w,k⟫) :
    Ceiling ⟨F,z,hz⟩ p (c+t*d) x := by
  intro b hb hb'
  obtain ⟨a,ha,ha',ha0⟩ := nonzero_between (show c < b - t*d by cash)
  obtain ⟨s,hs,hs',hs0⟩ :=
    nonzero_between (show d < (b - a + d) / (t+1) by cash)
  exact (h ha ha0).mix (g hs hs0) hb' (by intro k hv hw; rw [m]; cash)

end Ceiling

/-- Positive horizontal normal (frame unimportant). -/
def hdir (S : Scene) : Normal S := .horiz Classical.ofNonempty

lemma hdir_same (F : Frame S) : (hdir S).Same (.horiz F) := Normal.horiz_same _ _


namespace Normal

lemma comm_cell (n : Normal S) (e : n.f = F) {U : Set F.M} (hu : IsCell U) (hc : c ≠ 0) :
    Function.Commute (n.cut p c) (p.e F U) := by
  subst F
  intro x
  unfold cut
  rw [p.inter _ (isCell_half _ hc) hu,p.inter _ hu (isCell_half _ hc),inter_comm]

lemma Same.refl (n : Normal S) : Same n n := ⟨rfl,rfl⟩

def Compatible (n m : Normal S) : Prop :=
  ∃ a b, n.Same a ∧ m.Same b ∧ a.f = b.f

lemma Compatible.comm (h : Compatible n m) (hc : c ≠ 0) (hd : d ≠ 0) :
    Function.Commute (n.cut p c) (m.cut p d) := by
  obtain ⟨a,b,e,g,eq⟩ := h
  rw [e.cut_eq _ hc,g.cut_eq _ hd]
  exact a.comm _ b eq hc hd

lemma Compatible.symm (h : Compatible n m) : Compatible m n := by
  obtain ⟨a,b,e,g,eq⟩ := h
  exact ⟨b,a,g,e,eq.symm⟩

def Horizontal (n : Normal S) := n = hdir S ∨ n = - hdir S

lemma Horizontal.same (h : Horizontal n) (F : Frame S) : ∃ a, n.Same a ∧ a.f = F := by
  rcases h with rfl|rfl
  · exact ⟨_,hdir_same F,rfl⟩
  · exact ⟨_,(hdir_same F).neg,rfl⟩

lemma Horizontal.compat (h : Horizontal n) (m : Normal S) : Compatible n m := by
  obtain ⟨a,e,eq⟩ := h.same m.f
  exact ⟨a,m,e,.refl m,eq⟩

lemma Horizontal.comm (h : Horizontal n) {U : Set F.M} (hu : IsCell U) (hc : c ≠ 0) :
    Function.Commute (n.cut p c) (p.e F U) := by
  obtain ⟨a,e,eq⟩ := h.same F
  rw [e.cut_eq _ hc]
  exact a.comm_cell eq hu hc

lemma horiz_pos : (hdir S).Horizontal := Or.inl rfl
lemma horiz_neg : (-hdir S).Horizontal := Or.inr rfl

end Normal

/-! ## Lines in tripod frames -/

/-- A line through two rays. -/
structure Line where
  axis : Axis
  fst : Fin 3
  snd : Fin 3
  ne : fst ≠ snd
deriving DecidableEq

namespace Line

instance : Finite Line :=
  Finite.of_injective (fun l => (l.axis,l.fst,l.snd))
    (by rintro ⟨i,r,s,h⟩ ⟨j,t,u,g⟩ e; cases e; rfl)

instance : InvolutiveNeg Line where
  neg l := ⟨l.axis,l.snd,l.fst,l.ne.symm⟩
  neg_neg _ := rfl

variable (l : Line)

@[simp] lemma neg_axis : (-l).axis = l.axis := rfl
@[simp] lemma neg_fst : (-l).fst = l.snd := rfl
@[simp] lemma neg_snd : (-l).snd = l.fst := rfl

def base (i : Axis) : Line := ⟨i,0,1,by decide⟩

@[simp] lemma axis_base (i : Axis) : (base i).axis = i := rfl

/-- Same first ray. -/
def Fork (l m : Line) := l.axis = m.axis ∧ l.fst = m.fst

def Compatible (l m : Line) := l = m ∨ l = -m ∨ l.axis ≠ m.axis


namespace Compatible

variable {l m : Line}

lemma symm (h : l.Compatible m) : m.Compatible l := by
  rcases h with rfl|rfl|h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (neg_neg _).symm)
  · exact Or.inr (Or.inr h.symm)

lemma neg (h : l.Compatible m) : (-l).Compatible m := by
  rcases h with rfl|rfl|h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (neg_neg _)
  · exact Or.inr (Or.inr h)

lemma refl (l : Line) : l.Compatible l := Or.inl rfl

lemma diff (h : l.axis ≠ m.axis) : l.Compatible m := Or.inr (Or.inr h)

end Compatible

variable (T : Tripods S)

def apt := (T.line l.axis _ _ l.ne).choose
def frame := Frame.ofApt (l.apt T)

def wrap (F : Frame S) (x : F.E) (hx : x ≠ 0) (c : ℝ) : Normal S :=
  ⟨F, xy c x, fun e => hx (congrArg (·.snd) e)⟩

def tilt := wrap (l.frame T) (1 : ℝ) (show (1:ℝ) ≠ 0 from one_ne_zero)

lemma site_wrap (x : F.E) (hx : x ≠ 0) :
    (wrap F x hx c).site = (c, F.apt.y x) := rfl

lemma site_neg_wrap (x : F.E) (hx : x ≠ 0) :
    (-wrap F x hx c).site = (-c, F.apt.y (-x)) := rfl

lemma site : (l.tilt T c).site = (c, T.ray l.axis l.fst) :=
  Prod.ext rfl (T.line l.axis _ _ l.ne).choose_spec.1

lemma site_neg : (-(l.tilt T c)).site = (-c, T.ray l.axis l.snd) :=
  Prod.ext rfl (T.line l.axis _ _ l.ne).choose_spec.2

lemma tilt_flip (c : ℝ) : ((-l).tilt T c).Same (-l.tilt T (-c)) := by
  simp [Normal.Same,site_neg,site]

lemma flip (c : ℝ) : ((-l).tilt T (-c)).Same (-l.tilt T c) := by
  simpa using tilt_flip l T (-c)

variable {l r : Line}

lemma Fork.site (h : l.Fork r) (c : ℝ) : (l.tilt T c).site = (r.tilt T c).site := by
  rw [Line.site,Line.site,h.1,h.2]

lemma staffed (x : F.E) (hx : x ≠ 0) (h : F.apt.y x = T.ray l.axis l.fst)
    (g : F.apt.y (-x) = T.ray l.axis l.snd) (c : ℝ) :
    (l.tilt T c).Same (wrap F x hx c) := by
  simp [Normal.Same,site,site_neg,site_wrap,site_neg_wrap,h,g]

lemma Compatible.tilt (e : l.Compatible r) (c d : ℝ) :
    (l.tilt T c).Compatible (r.tilt T d) := by
  rcases e with rfl|rfl|h
  · exact ⟨_,_,.refl _,.refl _,rfl⟩
  · exact ⟨_,_,r.tilt_flip T c,.refl _,rfl⟩
  obtain ⟨F,x,y,hx,hy,x1,x2,y1,y2⟩ := T.pair _ _ h _ _ _ _ l.ne r.ne
  exact ⟨_,_,staffed T x hx x1 x2 _,staffed T y hy y1 y2 _,rfl⟩

end Line

/-- At horizontal rate t one can adjust the tilt. -/
lemma Ceiling.tilt {T : Tripods S} {l : Line} {b t : ℝ}
    (h : Ceiling (l.tilt T c) p b x)
    (up : Ceiling (hdir S) p t x) (lo : Ceiling (-hdir S) p (-t) x) (d : ℝ) :
    Ceiling (l.tilt T d) p (b + (d-c)*t) x := by
  let F := l.frame T
  let u : F.E := (1:ℝ)
  let w : ℝ → F.M := fun a => xy a u
  have ne (a : ℝ) : w a ≠ 0 := (l.tilt T a).ne
  have hh : Ceiling ⟨F,w c,ne c⟩ p b x := h
  rcases le_total c d with e|e
  · exact hh.mix (up.cross (hdir_same F).1) (sub_nonneg.mpr e) (by
      intro k
      change ⟪xy d u,k⟫ = ⟪xy c u,k⟫ + _ * ⟪F.H,k⟫
      rw [Normal.inner_xy,Normal.inner_xy,Normal.inner_horiz]
      cash)
  rw [show (d-c)*t=(c-d)*(-t) by cash]
  exact hh.mix (lo.cross (hdir_same F).2) (sub_nonneg.mpr e) (by
    intro k
    change ⟪xy d u,k⟫ = ⟪xy c u,k⟫ + _ * ⟪-F.H,k⟫
    rw [Normal.inner_xy,Normal.inner_xy,inner_neg_left,Normal.inner_horiz]
    cash)

end OAI.NumberTheory.RankCircuits.Sharp
