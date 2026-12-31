module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Sample
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Ferry.Localize

/-!
The invariant when i activation steps remain. Tested on local points,
it extends to all sound tests where u,d have local equations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {s : Parameter H}
  {B B' : R.Alg}

variable {x : X B} {a : B} {z : WittVector R.p B} {r : B}
  {d : EStamp G} {i n : ℕ}
  {w : Through T j t u Z} {I : QIdeal Z}

/-- Universal probe at the full depth r of the bare stamp. -/
structure Peak (T : Trait S) (j : S.Panel) (t : Parameter G) (u : EStamp G)
    (x : X B) (a : B) (z : WittVector R.p B) (r : B) : Prop
    extends Sample T j t u x z r where
  at_param : t.val x = a
  reg : IsLeftRegular a
  full : u.ideal.val x = Ideal.span {r}

lemma Sound.peak (h : Sound t x) (hr : u.ideal.val x = Ideal.span {r}) :
    Peak T j t u x (t.val x) (pegTag T j (t.val x)) r :=
  ⟨⟨h.perfect, hr.le, rfl⟩,rfl,h.reg,hr⟩

abbrev Equation {k : Type} [CommRing k] {X : Space k} {G : GD X} (u : EStamp G)
    {A} (x : X A) (r : A) :=
  u.ideal.val x = Ideal.span {r}

lemma Equation.exists_local (u : EStamp G) (x : X B) [IsLocalRing B] :
    ∃ r, Equation u x r :=
  (u.stamp.principal x).1

lemma Equation.map (hr : Equation u x r) (φ : B ⟶ B') {x' : X B'} (h : X.map φ x = x') :
    Equation u x' (φ r) := by
  rw [Equation, ← h, u.ideal.naturality, hr, Ideal.map_span, Set.image_singleton]

lemma Equation.dvd (hr : Equation u x r) {b} (hb : Equation d x b)
    (le : u.ideal ≤ d.ideal) : b ∣ r :=
  Ideal.span_singleton_le_span_singleton.mp (hr.ge.trans ((le x).trans hb.le))

lemma Equation.mul (hr : Equation u x r) {b} (hb : Equation d x b) :
    Equation (u.mul d) x (r*b) := by
  rw [Equation, EStamp.mul_ideal, ← Ideal.span_singleton_mul_span_singleton, ← hr, ← hb]
  rfl

namespace Peak
variable (p : Peak T j t u x a z r)

lemma equation : Peak T j t u x a z r → Equation u x r :=
  Peak.full

include p in
lemma sound : Sound t x := ⟨p.perfect, by rw [p.at_param]; exact p.reg⟩

include p in
lemma wideAt : Wide a z := p.at_param ▸ p.toSample.wide

/-- K = inverse image of marker ideal, contains [r]. -/
def pool (p : Peak T j t u x a z r) (w : Through T j t u Z) (I : QIdeal Z) : Ideal (Modulo z) :=
  (p.toSample.ideal w I).comap (reduce _)

lemma pool_mem : stamp z r ∈ p.pool w I :=
  ker_le_comap _ _ (RingHom.mem_ker.mpr (reduce_zero.mpr dvd_rfl))

lemma pool_fg (hi : I.FG) : (p.pool w I).FG :=
  fg_unmod (hi _)

include p in
lemma dvd_pow (c : Cap t u n) : r ∣ a^n := p.at_param ▸ p.toSample.dvd c

lemma pool_pow (c : Cap t u n) : p.wideAt.ferry.lift a ^ n ∈ p.pool w I := by
  rw [← map_pow]
  exact Ideal.mem_of_dvd _ (map_dvd _ (p.dvd_pow c)) p.pool_mem

lemma map_pool {x' : X B'} {a' z' r'} (q : Peak T j t u x' a' z' r')
    (φ : B ⟶ B') (h : X.map φ x = x') :
    Ideal.map (changeTag φ.hom.toRingHom (p.toSample.map_tag q.toSample φ h)) (p.pool w I) =
      q.pool w I := by
  have e := p.equation.map φ h
  have h1 := e.dvd q.equation le_rfl
  have h2 := q.equation.dvd e le_rfl
  unfold pool
  rw [Basin.map_unmod_change _ _ h1 h2, p.toSample.map_ideal q.toSample φ h]

lemma push {y : Y B} {f : Y ⟶ X} {g : H.Map G f}
    (p : Peak T j s (u.pull g) y a z r) (h : Along s t f) :
    Peak T j t u (f.app y) a z r :=
  { p with
    tag := by rw [h]; exact p.tag
    at_param := (h y).trans p.at_param }

end Peak

structure Level (w : Through T j t u Z) (I : QIdeal Z) (d : EStamp G) (i : ℕ) : Prop where
  le : u.ideal ≤ d.ideal
  approx {B : R.Alg} [IsLocalRing B] {x : X B} {a z r}
    (p : Peak T j t u x a z r) {b} (e : Equation d x b) :
    p.wideAt.ferry.Approx (p.pool w I) b i

lemma Level.pull {f : Y ⟶ X} (l : Level w I d i) (g : H.Map G f) (h : Along s t f) :
    Level (w.pull g h) I (d.pull g) i where
  le _ y := l.le (f.app y)
  approx p _ e := l.approx (p.push h) e

lemma Level.approx_all (l : Level w I d i) (c : Cap t u n)
    (p : Peak T j t u x a z r) {b} (e : Equation d x b) :
    p.wideAt.ferry.Approx (p.pool w I) b i := by
  have hb := (p.equation.dvd e l.le).trans (p.dvd_pow c)
  apply p.wideAt.ferry.of_cleared (p.pool_pow c) hb
  intro P hP
  let φ := toLoc P.primeCompl
  have q := (p.sound.loc P.primeCompl).peak (T := T) (j := j) (p.equation.map φ rfl)
  apply p.wideAt.ferry.cleared_of_local _ (p.pool_pow c) hb q.wideAt.ferry
    (by rw [← p.at_param]; exact t.map φ x) (q.wideAt.regular q.reg)
    (changeTag φ.hom.toRingHom (p.toSample.map_tag q.toSample φ rfl))
    (changeTag_stamp _ _)
  rw [p.map_pool q φ rfl]
  exact l.approx q (e.map φ rfl)

lemma Ferry.Approx.change {R S : Type} [CommRing R] [CommRing S]
    {t : R} {f : Ferry t S} {K : Ideal S} {d e : R}
    (h : f.Approx K d i) (eq : Ideal.span {d} = Ideal.span {e}) :
    f.Approx K e i where
  le := h.le.trans (Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd _ (Ideal.span_singleton_le_span_singleton.mp eq.le)))
  mem := Ideal.mem_of_dvd _ (mul_dvd_mul
    (map_dvd _ (Ideal.span_singleton_le_span_singleton.mp eq.ge)) dvd_rfl) h.mem

lemma Level.start (c : Cap t u n) (one : ∀ ⦃B⦄ (x : X B), Equation d x 1) :
    Level w I d n where
  le B x := by rw [one x, Ideal.span_singleton_one]; exact le_top
  approx p _ e := Ferry.Approx.change
    (Ferry.approx_one (p.pool_pow c)) ((one _).symm.trans e)

lemma Cut.level (cut : Cut w I d) : Level w I d 0 where
  le := cut.le
  approx p b e := by
    have h := (Basin.ideal_iff (p.equation.dvd e cut.le)
      (I := p.toSample.ideal w I)).mpr (cut.image p.toSample.probe p.sound.reg e)
    rw [Peak.pool, h]
    exact ⟨le_rfl, by rw [pow_zero, mul_one]; exact Ideal.mem_span_singleton_self _⟩

lemma Level.cut (l : Level w I d 0) : Cut w I d where
  le := l.le
  image {B C} _ {x r _ b} s reg e := by
    obtain ⟨r',er⟩ := Equation.exists_local u x
    have dr := Ideal.span_singleton_le_span_singleton.mp (er.ge.trans s.divides)
    have p := Sound.peak (T := T) (j := j) ⟨s.perfect,reg⟩ er
    have m := (Basin.ideal_iff (er.dvd e l.le)
      (I := p.toSample.ideal w I)).mp (l.approx p e).exactly
    have s' := s.extend er.le dr
    rw [← w.same s' s dr]
    exact p.toSample.pour_span _ _ s' _ m

lemma Cut.peak (cut : Cut w I d) (c : Cap t u n)
    (p : Peak T j t u x a z r) {b} (e : Equation d x b) :
    p.toSample.ideal w I = Ideal.span {Basin.hand z r b} :=
  (Basin.ideal_iff (p.equation.dvd e cut.le)).mp (cut.level.approx_all c p e).exactly

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
