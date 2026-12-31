module

public import Mathlib.Algebra.Field.Periodic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fade
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FrameBasic

/-!
# Stationary band densities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Filter
open scoped Topology

variable {L : ℝ} {t : Terrain} {B C D : t.Frame L}

open Terrain.Frame

abbrev breadth (B : t.Frame L) := B.val.band.len

@[simp] lemma breadth_slide (B : t.Frame L) (x) : breadth (slide B x) = breadth B :=
  B.val.band.shift_len _

@[simp] lemma slide_zero (B : t.Frame L) : slide B 0 = B := by
  simp [slide]

lemma slide_slide (B : t.Frame L) (x y) :
    slide (slide B x) y = slide B (x+y) := by
  apply Subtype.ext
  simp only [slide, FBand.shift_add, neg_add_rev, Real.exp_add, mul_assoc]

lemma SplitFrame.slide (h : SplitFrame B C D) (x) :
    SplitFrame (Terrain.Frame.slide B x) (Terrain.Frame.slide C x) (Terrain.Frame.slide D x) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,
    congrArg (_ * ·) h.cage, congrArg (_ * ·) h.dage, congrArg (· + _) h.lo,
    congrArg (· + _) h.mid, congrArg (· + _) h.hi⟩
  · exact (FBand.shift_le_shift_iff _ _ x).mpr h.cle.1
  · exact (congrArg (_ * ·) h.cage).le
  · exact (FBand.shift_le_shift_iff _ _ x).mpr h.dle.1
  · exact (congrArg (_ * ·) h.dage).le

abbrev Raster (t : Terrain) (L : ℝ) := t.Frame L → ℝ → ℝ

/-- Bounded nonnegative density in age-duration product, depending only on band. -/
structure Floats (g : Raster t L) : Prop where
  nonneg (B : t.Frame L) {d} : 0 < d → 0 ≤ g B d
  bdd : ∃ K : ℝ, ∀ B d, 0 < d → g B d ≤ K
  band {B C : t.Frame L} {d d' : ℝ} :
    B.val.band = C.val.band → 0 < d → 0 < d' → g B d = g C d'
  split {B C D : t.Frame L} {d} :
    SplitFrame B C D → 0 < d →
    g B d * breadth B = g C d * breadth C + g D d * breadth D

def Still (g : Raster t L) : Prop :=
  ∀ B C d d', 0 < d → 0 < d' → g B d = g C d'

namespace Floats

variable {g : Raster t L} (h : Floats g)
include h

/-- A short positive shift changes unnormalized density by at most (bound)*(distance),
by splitting at overlap endpoints. -/
private lemma step {x K d : ℝ} (hn : 0 ≤ x) (hK : ∀ B, g B d ≤ K) (hd : 0 < d)
    (B : t.Frame L) :
    |g (slide B x) d - g B d| * breadth B ≤ K * x := by
  have p : 0 < breadth B := B.val.band.len_pos
  rcases hn.eq_or_lt with rfl|hp
  · simp
  have bound (C D) : |g C d - g D d| ≤ K := abs_le.mpr (by
    constructor
    · linarith [hK D,h.nonneg C hd]
    · linarith [hK C,h.nonneg D hd])
  rcases le_or_gt (breadth B) x with far|near
  · exact mul_le_mul (bound _ _) far p.le ((h.nonneg B hd).trans (hK _))
  let B' := slide B x
  have lo : B'.val.band.lo = B.val.band.lo + x := rfl
  have hi : B'.val.band.hi = B.val.band.hi + x := rfl
  have lt : B'.val.band.lo < B.val.band.hi := by
    rw [lo]; unfold breadth FBand.len at near; linarith
  obtain ⟨C,D,s,ex⟩ := frame_split B (by rw [lo]; linarith) lt
  obtain ⟨A,E,u,ey⟩ := frame_split B' lt (by rw [hi]; linarith)
  have same : A.val.band = D.val.band := by
    ext
    · rw [u.lo,← ex,s.mid]
    · rw [ey,s.hi]
  have bc : breadth C = x := by unfold breadth FBand.len; rw [s.lo,ex,lo]; ring
  have be : breadth E = x := by unfold breadth FBand.len; rw [u.hi,hi,← u.mid,ey]; ring
  have eq : (g B' d - g B d) * breadth B = (g E d - g C d) * x := by
    have t := h.split u hd
    rw [show breadth B' = _ from breadth_slide B x, h.band same hd hd, be,
      show breadth A = breadth D from congrArg FBand.len same] at t
    rw [sub_mul,t,h.split s hd,bc]; ring
  rw [← abs_of_pos p, ← abs_mul, eq, abs_mul,abs_of_pos hp]
  gcongr
  exact bound _ _

lemma continuous (B : t.Frame L) {d} (hd : 0 < d) :
    Continuous (fun x => g (slide B x) d) := by
  obtain ⟨K,hK⟩ := h.bdd
  have p : 0 < breadth B := B.val.band.len_pos
  have hk : 0 ≤ K := (h.nonneg B hd).trans (hK B d hd)
  have e (x y : ℝ) (hxy : x ≤ y) :
      dist (g (slide B x) d) (g (slide B y) d) ≤ K / breadth B * dist x y := by
    have t := h.step (sub_nonneg.mpr hxy) (fun C => hK C d hd) hd (slide B x)
    rw [breadth_slide, slide_slide, add_sub_cancel] at t
    rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hxy), div_mul_eq_mul_div, le_div_iff₀ p]
    exact t
  refine (LipschitzWith.of_dist_le_mul (K := ⟨_, div_nonneg hk p.le⟩) ?_).continuous
  intro x y
  rcases le_total x y with hxy|hyx
  · exact e x y hxy
  · rw [dist_comm, dist_comm x]; exact e y x hyx

lemma still (r : ∀ B d, 0 < d → ∀ x, g (slide B x) d = g B d) :
    Still g := by
  intro B C d d' hd hd'
  rw [h.band (B := C) rfl hd' hd]
  have same {A E} (e : breadth A = breadth E) : g A d = g E d := by
    let x := A.val.band.lo - E.val.band.lo
    rw [← r E d hd x]
    apply h.band _ hd hd
    change _ = E.val.band.shift x
    unfold breadth FBand.len at e
    ext <;> simp [FBand.shift, x]; linarith
  have small (A : t.Frame L) (n : ℕ) :
      ∃ E, g E d = g A d ∧ breadth E = breadth A / 2^n := by
    induction n with
    | zero => exact ⟨A,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨E,he,w⟩ := ih
      have p : 0 < breadth E := E.val.band.len_pos
      obtain ⟨X,Y,s,l⟩ := split_len E (half_pos p) (half_lt_self p)
      have exy : breadth X = breadth Y := by
        change breadth X = _ at l
        linarith [show breadth E = breadth X + breadth Y from s.len]
      refine ⟨X,?_, l.trans ?_⟩
      · rw [← he]
        apply mul_right_cancel₀ p.ne'
        rw [h.split s hd, ← same exy, ← mul_add,
          ← show breadth E = _ from s.len]
      · rw [w, pow_succ]; ring
  have step (E : t.Frame L) (n : ℕ) (Z : t.Frame L)
      (hn : breadth Z < n * breadth E) :
      g E d * (breadth Z - breadth E) ≤ g Z d * breadth Z := by
    induction n generalizing Z with
    | zero => simp at hn; exact False.elim ((not_lt_of_gt Z.val.band.len_pos) hn)
    | succ n ih =>
      rcases le_or_gt (breadth Z) (breadth E) with le|lt
      · exact (mul_nonpos_of_nonneg_of_nonpos (h.nonneg _ hd) (sub_nonpos.mpr le)).trans
          (mul_nonneg (h.nonneg _ hd) Z.val.band.len_pos.le)
      obtain ⟨X,Y,s,l⟩ := split_len Z E.val.band.len_pos lt
      have b : breadth Z = breadth X + breadth Y := s.len
      have l' : breadth X = breadth E := l
      have rY : breadth Y < n * breadth E := by
        push_cast at hn
        linarith
      rw [h.split s hd, b,l', same l']
      linarith [ih Y rY]
  have le (A Z : t.Frame L) : g A d ≤ g Z d := by
    apply le_of_mul_le_mul_right _ Z.val.band.len_pos
    have t : Tendsto (fun n : ℕ => breadth Z - breadth A / 2^n) atTop (𝓝 (breadth Z)) := by
      simpa using (tendsto_const_nhds (x := breadth Z)).sub
        ((tendsto_const_nhds (x := breadth A)).div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
    apply le_of_tendsto (tendsto_const_nhds.mul t)
    exact Eventually.of_forall fun n => by
      obtain ⟨E,h1,h2⟩ := small A n
      rw [← h1,← h2]
      obtain ⟨m,hm⟩ := exists_nat_gt (breadth Z / breadth E)
      exact step E m Z ((div_lt_iff₀ E.val.band.len_pos).mp hm)
  exact le_antisymm (le B C) (le C B)

end Floats

variable {σ : Roster}

def StillAll (p : FilmScreen σ t L) : Prop := ∀ e, Still (p e)

namespace Luster

variable (m : Luster) {p q : FilmScreen σ t L}

lemma constant (c : ℝ) : m.has (fun _ => c) c := by simpa [m.one] using m.const c

lemma fade_floats (h : m.Fade p q) {e} (hp : Floats (p e)) : Floats (q e) where
  nonneg B _ hd := (m.constant 0).le' (h _ _ _ hd) (fun _ => hp.nonneg _ hd)
  bdd := by
    obtain ⟨K,hK⟩ := hp.bdd
    exact ⟨K,fun B d hd => (h _ _ _ hd).le' (m.constant K) (fun _ => hK _ _ hd)⟩
  band hb hd hd' :=
    (h _ _ _ hd).eq' (h _ _ _ hd') (fun _ =>
      hp.band (congrArg (FBand.shift · _) hb) hd hd')
  split s hd := by
    refine ((h _ _ _ hd).mul _).eq'
      (((h _ _ _ hd).mul _).add ((h _ _ _ hd).mul _)) ?_
    intro u
    simpa only [breadth_slide] using hp.split (s.slide u) hd

lemma fade_still (h : m.Fade p q) (hp : ∀ e, Floats (p e)) :
    StillAll q := by
  intro e
  refine (m.fade_floats h (hp e)).still ?_
  intro B d hd x
  obtain ⟨K,hK⟩ := (hp e).bdd
  refine (h e (slide B x) d hd).eq'
    (m.shift (K := K) (h e B d hd) ?_ x)
    (fun u => by rw [slide_slide, add_comm x u])
  intro u
  rw [abs_of_nonneg ((hp e).nonneg _ hd)]
  exact hK _ _ hd

lemma zero_periodic {f : ℝ → ℝ} {r K : ℝ} (hr : 0 < r)
    (per : Function.Periodic f r) (nn : ∀ x, 0 ≤ f x) (cont : Continuous f)
    (hb : ∀ x, |f x| ≤ K) (h : m.has f 0) : ∀ x, f x = 0 := by
  intro x
  by_contra hx
  have pn := lt_of_le_of_ne (nn x) (Ne.symm hx)
  let U (t : ℝ) := {u : ℝ | f x / 2 < f (u+t)}
  have o (t) : IsOpen (U t) :=
    isOpen_lt continuous_const (cont.comp (continuous_id.add continuous_const))
  have c : Set.Icc 0 r ⊆ ⋃ t, U t := fun u _ =>
    Set.mem_iUnion.mpr ⟨x-u, show f x / 2 < _ by rw [add_sub_cancel]; linarith⟩
  obtain ⟨s,hc⟩ := isCompact_Icc.elim_finite_subcover U o c
  let g u := ∑ t ∈ s, f (u+t)
  have pg : Function.Periodic g r := by
    intro y
    exact Finset.sum_congr rfl fun t _ => by rw [add_right_comm y, per]
  have mg : m.has g 0 := by
    unfold g
    clear pg hc g
    induction s using Finset.induction_on with
    | empty => simpa using m.constant 0
    | @insert t s hn ih => simpa [hn] using (m.shift h hb t).add ih
  refine (half_pos pn).not_ge ((m.constant _).le' mg ?_)
  intro u
  obtain ⟨y,hy,e⟩ := pg.exists_mem_Ico₀ hr u
  obtain ⟨t,ht,hu⟩ := Set.mem_iUnion₂.mp (hc (Set.Ico_subset_Icc_self hy))
  change f x / 2 ≤ g u
  rw [e]
  exact le_trans (show f x / 2 ≤ f (y+t) from le_of_lt hu)
    (Finset.single_le_sum (f := fun t => f (y+t)) (fun _ _ => nn _) ht)

end Luster

open Packet

/-- Age-stage screen property: all densities depend only on frequency band, and
those on one wheel have a common spatial period there. -/
structure Beams (q : FilmScreen σ t L) : Prop where
  floats (e) : Floats (q e)
  joint (p : t.good) : ∃ r : ℝ, 0 < r ∧ ∀ {a} (e : PPTerm σ.Local a) (B) {d},
    0 < d → Function.Periodic (fun x => q (.joint p e) (slide B x) d) r

lemma Beams.reflect {m : Luster} {q z : FilmScreen σ t L}
    (h : Beams q) (f : m.Fade q z) {p : t.good}
    {a b} {e : PPTerm σ.Local a} {e' : PPTerm σ.Local b} {d} (hd : 0 < d)
    (hq : ∀ B, q (.joint p e) B d ≤ q (.joint p e') B d)
    {B} (hz : z (.joint p e) B d = z (.joint p e') B d) :
    q (.joint p e) B d = q (.joint p e') B d := by
  obtain ⟨r,hr,per⟩ := h.joint p
  have he := h.floats (.joint p e)
  have he' := h.floats (.joint p e')
  obtain ⟨K,hK⟩ := he'.bdd
  have dif := (f (.joint p e') B d hd).sub (f (.joint p e) B d hd)
  rw [hz, sub_self] at dif
  let g x := q (.joint p e') (slide B x) d - q (.joint p e) (slide B x) d
  have nn (x) : 0 ≤ g x := sub_nonneg.mpr (hq _)
  have bd (x) : |g x| ≤ K := by
    rw [abs_of_nonneg (nn x)]
    exact (sub_le_self _ (he.nonneg _ hd)).trans (hK _ _ hd)
  have hx : g 0 = 0 := m.zero_periodic hr ((per e' B hd).sub (per e B hd)) nn
    ((he'.continuous B hd).sub (he.continuous B hd)) bd dif 0
  symm
  simpa [g, sub_eq_zero] using hx

/-- End-to-end effect of stationarization on the screen. -/
def Relights (s z : FilmScreen σ t L) : Prop :=
  ∃ (q : FilmScreen σ t L) (m : Luster), Focus s q ∧ Beams q ∧ m.Fade q z

lemma Relights.still {s z : FilmScreen σ t L} (h : Relights s z) : StillAll z :=
  let ⟨_,m,_,hb,f⟩ := h
  m.fade_still f hb.floats

/-- If ordered joint readings agree after stationarization,
the original discrepancy can be made arbitrarily small at the same
band (and in fixed age:duration ratio). -/
lemma Relights.reflect {s z : FilmScreen σ t L} (h : Relights s z)
    {p : t.good} {a b} {e : PPTerm σ.Local a} {e' : PPTerm σ.Local b}
    (hs : ∀ B d, 0 < d → s (.joint p e) B d ≤ s (.joint p e') B d)
    {B d} (hd : 0 < d) (hz : z (.joint p e) B d = z (.joint p e') B d)
    {c : ℝ} (lower : ∀ k : Shrinker, c ≤
      s (.joint p e') (shrink B k k.2) (k*d) - s (.joint p e) (shrink B k k.2) (k*d)) :
    c ≤ 0 := by
  obtain ⟨q,m,⟨l,_,_,a⟩,b,f⟩ := h
  have eq := b.reflect f hd (fun C =>
    le_of_tendsto_of_tendsto (a _ C d hd) (a _ C d hd)
      (Eventually.of_forall fun k => hs _ _ (mul_pos k.2 hd))) hz
  have t := (a (.joint p e') B d hd).sub (a (.joint p e) B d hd)
  rw [eq, sub_self] at t
  exact ge_of_tendsto t (Eventually.of_forall lower)

variable {f : Fixture L}

/-- Interface for age-stage geometry. -/
def Sparks (f : Fixture L) (t : Terrain) : Prop :=
  ∀ {v w : Venue f} {σ} (x : Film v σ t) (y : Film w σ t),
    x.Hot → y.Hot → Focus x.profile y.profile → Beams y.profile

theorem League.relight (s : League f t) (hs : Sparks f t)
    {v} (hv : s.Member v) :
    ∃ w, s.Member w ∧
      ∀ {σ} (x : Film v σ t), x.Hot →
        ∃ y : Film w σ t, y.Hot ∧ x.Record ⊆ y.Record ∧ y.mass = 1 ∧
          Relights x.profile y.profile := by
  obtain ⟨v',r,h⟩ := s.studio.focus v
  obtain ⟨m,w,r',g⟩ := s.studio.fade v'
  refine ⟨w,r'.member (r.member hv), fun x hx => ?_⟩
  obtain ⟨y,hy,r₁,q⟩ := h x hx
  obtain ⟨z,hz,r₂,mz,zf⟩ := g y hy
  exact ⟨z,hz,r₁.trans r₂,mz, y.profile,m,q,hs x y hx hy q,zf⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
