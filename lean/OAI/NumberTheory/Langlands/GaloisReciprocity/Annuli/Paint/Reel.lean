module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint.Scent
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Flower

/-!
# Motion interface and completion of the F5 sweep reduction

Endpoint rotations are taken to be given functorially away from the node, on a
fixed germ/filter around identity in the tilt substitutions. The node crossing
axiom is separate from the other properties.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint

open Spindle Store Studio

variable {p : ℕ} [Fact p.Prime]

open Pricing Play Index Costume Matrix
open scoped Matrix.Norms.Elementwise

def Inside (p : ℕ) (d : Deck) : Prop := 1 / (p:ℝ) < d.lo ∧ d.hi < p
def Calm (p : ℕ) (d : Deck) : Prop := Inside p d ∧ 1 ∉ d

structure Leap (p : ℕ) (t : Taper) (a b : Aim) : Prop where
  left : Inside p (a.collar t)
  right : Inside p (b.collar t)
  low : (a.collar t).hi < 1
  high : 1 < (b.collar t).lo

omit [Fact p.Prime] in
lemma Leap.calm_left {t a b} (h : Leap p t a b) : Calm p (a.collar t) :=
  ⟨h.left, fun g => h.low.not_ge g.2⟩

omit [Fact p.Prime] in
lemma Leap.calm_right {t a b} (h : Leap p t a b) : Calm p (b.collar t) :=
  ⟨h.right, fun g => h.high.not_ge g.1⟩

def Contact (j : Stroke p) (r : ℝ) : Prop :=
  Deep p ((j.sub (Tilt.pFlat p)).sharp - p) r

variable [Theory] {I : Type} [Fintype I] [DecidableEq I]

variable (p I) in
structure Reel where
  spin : ∀ d, Stroke p → Change I (Bath p d)

namespace Reel

variable [WittData] (R : Reel p I)

structure Solid (j : Stroke p) : Prop where
  safe {d} (h : Calm p d) : Safe (R.spin d j)
  res {d e} (h : Calm p d) (k : Calm p e) (l : e ≤ d) :
    cross (pour l) (R.spin d j) = R.spin e j
  seam {d e} (h : Calm p d) (k : Calm p e)
      (l : Region.Fits ((p:ℝ) ^ (1:ℤ)) d.region e.region) :
    cross (B.phi p _ 1 l) (R.spin d j) = R.spin e j

def Rooted (beds : Gp p → Dress p I) (cutoff : ℝ) (j : Stroke p) : Prop :=
  ∀ g ∈ cut p cutoff, j = gstroke g → ∀ d, Calm p d →
    ∀ n ε, 0 < ε → ∃ D : Matrix I I ℤ,
      dist (D.map (Int.cast : ℤ → Bath p d)) (R.spin d j).val ≤ ε ∧
      ∀ i k, (beds g).act n (Pi.single k 1) i = D i k

structure Sound (beds : Gp p → Dress p I) : Prop where
  solid : ∀ᶠ j in germ p, R.Solid j
  root : ∃ cutoff, ∀ᶠ j in germ p, R.Rooted beds cutoff j
  scent : ∃ U ∈ germ p, ∀ d, Calm p d → ∀ i k, Scent U (fun j => (R.spin d j).val i k)

def Fare (c : I → Shade) (T : Tariff) (floor : ℝ) (j : Stroke p) : Prop :=
  ∀ n (t : Taper), floor ≤ t.D → ∀ a b, Leap p t a b →
    ∀ x : ℝ, 0 < x → Contact j (min (4 * t.D) (x - 1)) →
      Swap t c a.s b.s (echo n c (R.spin (a.collar t) j)) (echo n c (R.spin (b.collar t) j)) (T.charge t.D x)

def Priced (c : I → Shade) (T : Tariff) : Prop :=
  ∃ floor, ∀ᶠ j in germ p, R.Fare c T floor j

private structure Primed (low high : Gauge p) (t : Taper) (a : Aim) : Prop where
  near {j k} : j ∈ patch low → k ∈ patch low → high.Near j.sub k.sub →
    dist (R.spin (a.collar t) j).val (R.spin (a.collar t) k).val ≤ pRad p (2 * t.D)
  approx (s : Sample high) :
    ∃ F : Fiber p → Matrix I I (Raw p),
      (∀ i k, s.study.MRegOn s.dom (fun z => F z i k)) ∧
      ∀ z j, j ∈ patch low → s.Hit z j → Near (R.spin (a.collar t) j) (F z)

variable {R} {beds : Gp p → Dress p I} {c : I → Shade} {T : Tariff}
variable {low high : Gauge p} {t : Taper} {a : Aim}

private lemma primed
    (s : ∀ i k, Scent (patch low) (fun j => (R.spin (a.collar t) j).val i k)) :
    ∀ᶠ high in atTop, R.Primed low high t a := by
  have g := pRad_pos p (2 * t.D)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun k => (s i k).close _ g,
    eventually_all.mpr fun i => eventually_all.mpr fun k => (s i k).approx _ g]
    with high h l
  constructor
  · intro j k u v w
    rw [dist_eq_norm, Matrix.norm_le_iff g.le]
    intro i m
    rw [Matrix.sub_apply, ←dist_eq_norm]
    exact h i m j u k v w
  · intro b
    choose f reg ok using fun i m => l i m b
    refine ⟨fun z => Matrix.of (fun i m => f i m z), reg, fun z j u v => ?_⟩
    rw [Near, dist_eq_norm, Matrix.norm_le_iff g.le]
    intro i m
    rw [Matrix.sub_apply, ←dist_eq_norm]
    exact ok i m _ _ u v

variable [Digit.PeriodAPI] [Laws]

private lemma glaze {H : Hall p} (n : ℕ) (good : H.ch.Good H.low H.high)
    {j : Fiber p → Stroke p} (mem : ∀ z, j z ∈ patch H.low)
    (hit : ∀ z, H.ch.In z → (j z).sub = H.ch.mv z)
    (cl : Calm p (a.collar t))
    (prim : R.Primed H.low H.high t a)
    (s : ∀ j ∈ patch H.low, R.Solid j)
    (r : ∀ j ∈ patch H.low, R.Rooted beds H.c j) :
    Glaze H c beds t a.s (fun z => echo n c (R.spin (a.collar t) (j z))) := by
  have safe z := (s _ (mem z)).safe cl
  refine { cage := fun z _ => (echo_spin (safe z)).cage
           cost := fun z w _ _ => ((echo_spin (safe z)).cost).trans (echo_spin (safe w)).cost.symm
           agree := ?_
           match_root := ?_
           gen := ?_ }
  · intro g z hz
    have k : gstroke g ∈ patch H.low := hz.shallow
    have q := (s _ k).safe cl
    obtain ⟨D, d, e⟩ := r _ k _ hz.cut rfl _ cl n _ (pRad_pos p (2 * t.D))
    refine Eq.trans ?_ (echo_root q D d _ e)
    apply echo_near (safe z) q
    apply prim.near (mem z) k
    rw [hit z hz.mem]
    exact hz.match_high
  · intro z w u v h
    apply echo_near (safe z) (safe w)
    apply prim.near (mem z) (mem w)
    rw [hit _ u, hit _ v]
    exact h
  · intro S O h k
    obtain ⟨F, d, e⟩ := prim.approx ⟨H, S, O, good, h⟩
    apply garnish h.1 h.2.2.1 d
    intro z hz
    exact ⟨safe z, e _ _ (mem z) ⟨hz, (hit _ (h.2.1 hz)).symm⟩⟩

private def target (g : Grid p) (i : g.Piece) (d : g.Step) : Aim :=
  ⟨g.angle i d, g.angle_pos i d, g.angle_rat i d⟩

/-- The whole F5 sweep can now be done at once from soundness and the fare bound. -/
theorem supply (s : R.Sound beds) (m : R.Priced c T) : Supplied c beds T := by
  obtain ⟨cut, hr⟩ := s.root
  obtain ⟨U, u, k⟩ := s.scent
  obtain ⟨D, d⟩ := m
  obtain ⟨low, l⟩ := mem_germ.mp ((s.solid.and hr).and (inter_mem u d))
  have solid j hj := (l (a:=j) hj).1.1
  refine ⟨cut, low, D, fun n g t clear large => ?_⟩
  have inside i b : Inside p ((target g i b).collar t) := clear.1 i b
  have high i b (e : b ≠ g.start) : 1 < ((target g i b).collar t).lo :=
    clear.2.2.1 i b e
  have calm i b : Calm p ((target g i b).collar t) := by
    refine ⟨inside _ _, fun h => ?_⟩
    by_cases w : b = g.start
    · subst b; exact (clear.2.1 i).not_ge h.2
    · exact (high i b w).not_ge h.1
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun b =>
    primed (fun r m => (k _ (calm i b) r m).mono (show patch low ⊆ U from
      fun _ h => (l h).2.1))] with a pma ch good
  have st (z) : ∃ j ∈ patch low, ch.In z → j.sub = ch.mv z := by
    by_cases h : ch.In z
    · exact ⟨⟨_, (good.moves z h).norm⟩, good.near z h, fun _ => rfl⟩
    · exact ⟨1, one_mem_germ (patch_mem low), fun k => (h k).elim⟩
  choose j mem hit using st
  intro i
  let deck := fun b => (target g i b).collar t
  refine ⟨fun b z => echo n c (R.spin (deck b) (j z)), ?_, ?_, ?_⟩
  · intro b
    exact glaze n good mem hit (calm i b) (pma i b) solid (fun _ h => (l h).1.2)
  · intro z
    exact sew (g.seam i) ((solid _ (mem z)).seam (calm i _) (calm i _) _)
  intro b f e z hz x hx co
  have zsolid := solid _ (mem z)
  have fhi := high i f (show f ≠ g.start by
    intro r; subst f; exact e.not_ge b.property.1)
  split
  · subst b
    apply (l (mem z)).2.2 n t large _ _ ⟨inside i _, inside i f, clear.2.1 i, fhi⟩ x hx
    rw [Contact, hit _ hz]
    exact co
  · rename_i ne
    have alf : (deck b).hi ≤ (deck f).lo := (clear.2.2.2 i b f e).le
    let span : Deck := ⟨(deck b).lo, (deck f).hi, (deck b).pos,
      (deck b).le.trans (alf.trans (deck f).le)⟩
    have span_ok : Calm p span :=
      ⟨⟨(inside i b).1, (inside i f).2⟩, fun h => (high i b ne).not_ge h.1⟩
    have bl : deck b ≤ span := Deck.le_of _ le_rfl (alf.trans (deck f).le)
    have fl : deck f ≤ span := Deck.le_of _ ((deck b).le.trans alf) le_rfl
    exact swap_free bl fl (zsolid.safe (calm i b)) (zsolid.safe (calm i f)) _
      (zsolid.res span_ok (calm i b) bl) (zsolid.res span_ok (calm i f) fl)

end Reel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint
