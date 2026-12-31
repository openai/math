module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PaintWidth
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Swap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flow
public import OAI.NumberTheory.Langlands.ScreenPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.GaloisReciprocity.Conduct

/-!
# Width-zero zipper

Pulling a recital on U across isomorphisms of *only the width-zero slots*
with T (compatible with restriction and crossing). See `Zipper.laws`.
Provided we separately know

* fixedness (of every pulled glyph, at zero) on T, and
* backing of the pulled horizontals,

this succeeds. The W-axis is regained by generic and away-prime radial
extension of PP homs. One chosen away prime suffices in the definition.
Compatibility with all away primes: first on single pitch readings (there
every width is determined by specialization at pitch zero and crossing),
then on all wheel cuts by density (`Spokes`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Arith
open scoped Ac
open Ranked

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
  {T U : ETape P L}

/-- Width-zero slot isomorphisms. Pullback will go from U to T, and
extend to all widths. -/
structure Zipper (t : Terrain) (T U : ETape P L) where
  slot (X : t.Frame L) : IsoA (T.S X 0).obj (U.S X 0).obj
  res {X Y : t.Frame L} : Y ≤ X →
    (slot Y).hom ≫ₐ U.res X Y 0 = T.res X Y 0 ≫ₐ (slot X).hom
  cross {X Y : t.Frame L} {p i a b} : Cross p i X.val Y.val a b →
    (P.reduce p a b).map (slot Y).hom ≫ₐ U.cross p X Y 0 a b =
      T.cross p X Y 0 a b ≫ₐ (P.reduce p a b).map (slot X).hom

namespace Zipper
variable (z : Zipper t T U)

abbrev g (X : t.Frame L) := (T.S X 0).map (U.S X 0) (z.slot X).hom
abbrev r (p) (X : t.Frame L) (a b) := (P.reduce p a b).map (z.slot X).hom

theorem gi (X) : (z.g X).IsIso :=
  ((T.S X 0).mapIso (U.S X 0) _).hom_isIso

theorem ri (p X a b) : (z.r p X a b).IsIso :=
  (P.reduce p a b).map_isIso (z.slot X).hom_isIso

theorem rk_g (X y) : rk ((z.g X).pull y) = rk y := by
  calc
    _ = rk ((z.g X).push ((z.g X).pull y)) :=
      ((len R.G).sb_push_monic (z.gi X).monic _).symm
    _ = _ := by rw [(z.gi X).epic.push_pull]

theorem len_r (p X a b y) :
    (P.place p).len ((z.r p X a b).pull y).obj = (P.place p).len y.obj := by
  apply mul_left_cancel₀ (P.place p).weight_ne_zero
  rw [Place.weight_mul_len, Place.weight_mul_len,
    ← R.deg_push_of_monic (z.ri p X a b).monic ((z.r p X a b).pull y),
    (z.ri p X a b).epic.push_pull]

theorem cost (X : t.Frame L) (y) :
    (T.S X 0).d ((z.g X).pull y) = (U.S X 0).d y := by
  erw [← Bundle.d_iso _ _ (z.slot X), (z.gi X).epic.push_pull]

theorem metric (X y y') :
    dist ((z.g X).pull y) ((z.g X).pull y') = dist y y' := by
  rw [dist_eq_rdist, dist_eq_rdist]
  simp only [rdist, gap, ← Mor.pull_inf, rk_g]

variable (H : Fit T)

include H in
theorem sp (p) (X : t.Frame L) (a b y) :
    P.sp p a b (T.S X 0) ((z.g X).pull y) =
      (z.r p X a b).pull (P.sp p a b (U.S X 0) y) := by
  have := H.places.spec (Set.mem_univ p)
  apply (z.ri p X a b).monic.push_injective
  rw [(z.ri p X a b).epic.push_pull]
  refine eq_of_le_of_rk_ge
    ((P.spec p).push_sp_le a b (T.S X 0) (U.S X 0) (z.slot X).hom
      ((z.gi X).epic.push_pull y).le)
    (le_of_eq ?_)
  refine Eq.trans ?_ (R.deg_push_of_monic (z.ri p X a b).monic _).symm
  change rk ((P.spec p).sp _ _ _ _) = rk ((P.spec p).sp _ _ _ _)
  rw [Specialization.rk_sp, Specialization.rk_sp, rk_g]

def glyph (x : Glyph t U) : Glyph t T :=
  H.thread (fun _ => 0) (fun X => (z.g X).pull (x X 0))

theorem zero (x : Glyph t U) (X) : z.glyph H x X 0 = (z.g X).pull (x X 0) :=
  H.thread_self X

theorem rank (x : Glyph t U) (X w) : rk (z.glyph H x X w) = rk (x X 0) := by
  calc
    _ = rk (z.glyph H x X 0) := H.flow_rk (Current.carries_strand ..) w 0
    _ = _ := by rw [zero, rk_g]

variable {x : Glyph t U}

theorem pure (h : x.Pure .full)
    (fix : ∀ X : t.Frame L, Slot.Fixed T X 0 ((z.g X).pull (x X 0))) :
    (z.glyph H x).Pure .full := by
  refine Glyph.Stable.pure H (H.thread_stable fix) ?_ ?_
  · intro X Y l
    use 0
    rw [zero, zero, ← h.restrict trivial trivial l, ← Mor.seq_pull, ← Mor.seq_pull]
    unfold g ETape.resG
    rw [Bundle.map_seq_map, Bundle.map_seq_map, z.res l]
  · intro X Y Z s
    use 0
    rw [rank, rank, rank, h.split s trivial]

theorem pays {r ε c} (h : x.Pays .full r ε c) : (z.glyph H x).Pays .full r ε c := by
  intro X l
  obtain ⟨y,d,e⟩ := h X l
  refine ⟨(z.g X).pull y, ?_, ?_⟩
  · erw [zero, metric]
    exact d
  · erw [cost, rk_g]
    exact e

variable {p : t.good}

def ink (i : Ink t U p) : Ink t T p :=
  H.stroke (fun _ => 0) (fun j X a b => (z.r p X a b).pull (i j X 0 a b))

theorem point (i : Ink t U p) (j X a b) :
    z.ink H i j X 0 a b = (z.r p X a b).pull (i j X 0 a b) :=
  H.stroke_self j X a b

theorem carries (i : Ink t U p) (j) (X : t.Frame L) (a b) :
    (H.away (Fit.spare_ne p) X.val a b).Carries (fun w => z.ink H i j X w a b) :=
  Current.carries_strand ..

theorem length (i : Ink t U p) (j X w a b) :
    (P.place p).len (z.ink H i j X w a b).obj = (P.place p).len (i j X 0 a b).obj :=
  (H.away_len _ (z.carries H i j X a b) w 0).trans (by rw [point, len_r])

variable {i : Ink t U p}

theorem rebase (hi : i.Pure .full) (j) {X Y : t.Frame L} {a b k}
    (c : Cross p k X.val Y.val a b) (w) :
    (T.cross p X Y w a b).pull (z.ink H i (j+k) X w a b) = z.ink H i j Y w a b := by
  apply ((z.carries H i (j+k) X a b).back (H.crossR _ c)).equal
    (z.carries H i j Y a b) _ w
  use 0
  rw [point, point, ← hi.cross j trivial trivial c,
    ← Mor.seq_pull, ← Mor.seq_pull]
  unfold r
  rw [z.cross c]

theorem ink_pure (hi : i.Pure .full)
    (away : ∀ {q} (ne : q ≠ p.val) j (X : t.Frame L) {a b}, a ≤ b →
      (H.away ne X a b).Carries (fun w => z.ink H i j X w a b)) :
    (z.ink H i).Pure .full where
  away j _ _ _ _ _ _ ne _ _ l ab := away ne j _ ab l
  cross j _ _ _ _ _ _ _ _ c := z.rebase H hi j c _
  restrict := by
    intro j X Y w a b _ _ l ab
    apply ((z.carries H i j X a b).back (H.resR _ l a b)).equal
      (z.carries H i j Y a b) _ w
    use 0
    rw [point, point, ← hi.restrict j trivial trivial l ab,
      ← Mor.seq_pull, ← Mor.seq_pull]
    unfold r ETape.resR
    rw [← AF.map_seq, ← AF.map_seq, z.res l]
  pre := by
    intro j X w a b c _ ab bc
    apply ((z.carries H i j X a c).back (H.slide _ X a b a c)).equal
      (z.carries H i j X a b) _ w
    use 0
    rw [point, point, ← hi.pre j trivial ab bc, ← Mor.seq_pull, ← Mor.seq_pull]
    erw [← (P.place p).slide_nat]
  suf := by
    intro j X w a b c _ ab bc
    apply ((z.carries H i j X a c).push (H.slide _ X a c b c)).equal
      (z.carries H i j X b c) _ w
    use 0
    rw [point, point]
    apply (z.ri p X b c).monic.push_injective
    rw [(z.ri p X b c).epic.push_pull, ← Mor.seq_push]
    erw [← (P.place p).slide_nat, Mor.seq_push, (z.ri p X a c).epic.push_pull]
    exact hi.suf j trivial ab bc

theorem for_ink (hi : i.For .full x) (hx : (z.glyph H x).Stable .full) :
    (z.ink H i).For .full (z.glyph H x) := by
  have eq X w {a b} (ab : a ≤ b) :
      z.ink H i 0 X w a b = P.sp p a b _ (z.glyph H x X w) := by
    apply (z.carries H i 0 X a b).equal (H.away_sp _ (hx.flow H _ X) a b) _ w
    use 0
    rw [point,zero,z.sp H,hi.zero trivial ab]
  have rise : (z.ink H i).Sends (z.glyph H x) := by
    intro j Y a b ab
    obtain ⟨X,c⟩ := frame_cross p (-j) Y ab
    exact ⟨X,c,fun w => by
      simpa only [add_neg_cancel,eq X w ab] using z.rebase H hi.toPure j c w⟩
  refine ⟨z.ink_pure H hi.toPure (fun {_} ne j X {_ _} ab => rise.away H hx ne j X ab),
    (fun _ ab => eq _ _ ab), ?_⟩
  intro j X w a b _ ab
  apply (z.carries H i (j+t.N) X a b).equal (z.carries H i j X a b) _ w
  use 0
  rw [point,point,hi.periodic j trivial ab]

theorem flat (hi : (z.ink H i).Pure .full) (f : i.Flat .full) : (z.ink H i).Flat .full :=
  Ink.check_flat H hi (fun j X _ _ ab => ⟨0, by rw [point, point, f j trivial ab]⟩)

theorem splits {i' : Ink t U p} (hi : (z.ink H i).Pure .full) (hi' : (z.ink H i').Pure .full)
    (hx : (z.glyph H x).Stable .full) {j} (s : i.Splits i' .full j x) :
    (z.ink H i).Splits (z.ink H i') .full j (z.glyph H x) := by
  apply Ink.check_splits H hi hi' hx
  intro X a b ab
  use 0
  dsimp only
  rw [point, point, zero, z.sp H, ← Mor.pull_inf, ← Mor.pull_inf,
    ← (z.ri p X a b).epic.pull_sup]
  exact congrArg _ (s trivial ab)

end Zipper
end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Recital transfer through a zipper
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Blend Arith
open scoped Ac

namespace Zipper

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
  {T U : ETape P L}

def gridIso (A B : R.Bundle) (e : IsoA A.obj B.obj) (a : Mat) :
    IsoA (A.array a).obj (B.array a).obj where
  hom := A.objArrayHom B e.hom a
  inv := B.objArrayHom A e.inv a
  hom_inv := by rw [← Bundle.objArrayHom_seq,e.hom_inv,Bundle.objArrayHom_aid]
  inv_hom := by rw [← Bundle.objArrayHom_seq,e.inv_hom,Bundle.objArrayHom_aid]

variable (z : Zipper t T U)

def grid (a : Mat) : Zipper t (T.array a) (U.array a) where
  slot X := gridIso (T.S X 0) (U.S X 0) (z.slot X) a
  res := by
    intro X Y l
    change Bundle.objArrayHom .. ≫ₐ Bundle.objArrayHom .. =
      Bundle.objArrayHom .. ≫ₐ Bundle.objArrayHom ..
    rw [← Bundle.objArrayHom_seq, ← Bundle.objArrayHom_seq, z.res l]
  cross := by
    intro X Y p i l h c
    change (P.reduce p l h).map (Bundle.objArrayHom ..) ≫ₐ Place.arrayHom .. =
      Place.arrayHom .. ≫ₐ (P.reduce p l h).map (Bundle.objArrayHom ..)
    erw [Place.map_objArrayHom, Place.map_objArrayHom, ← Place.arrayHom_seq,
      ← Place.arrayHom_seq, z.cross c]

theorem grid_one (X : t.Frame L) :
    ((z.grid Mat.one).slot X).hom = (z.slot X).hom :=
  Bundle.objArrayHom_one _ _ _

section
variable {C : Ac.{0}} [Abel C]

def pullPP {A B : AF Mat C} (f : AT A B) (h : ∀ a, (f.app a).IsIso) :
    B.pp.Hom A.pp :=
  homOfTerm (fun {a} x => (f.app a).pull x) (by
    intro a e
    apply (h a).monic.push_injective
    rw [(h a).epic.push_pull]
    exact (Page.term_push (V := B.pp.pred)
      ⟨A,fun {a} x => (f.app a).pull x⟩ ⟨B,fun x => x⟩ f h
      (fun {_} _ => Mor.Epic.push_pull (h _).epic _) e).symm)

def strandPP (A : ℝ → AF Mat C) (j : ∀ a, Current (fun w => A w a))
    (f : ∀ u w, AT (A w) (A u)) (hf : ∀ u w a, (f u w).app a = (j a).f u w)
    (w : ℝ) : (A 0).pp.Hom (A w).pp :=
  homOfTerm (fun {a} x => (j a).strand 0 x w) (by
    let p (w) : Page (A 0).pp.pred C := ⟨A w,fun {a} x => (j a).strand 0 x w⟩
    intro a e
    apply ((j a).carries_strand 0 _).equal (y := fun w => (p w).term e) _ _ w
    · intro u v uv
      rw [← hf]
      apply Page.term_push (p v) (p u) (f u v)
      · intro b; erw [hf]; exact (j b).iso uv
      intro b x
      erw [hf]
      exact (j b).carries_strand 0 x uv
    · refine ⟨0, ((j a).strand_self 0 _).trans ?_⟩
      change _ = e.eval (S := (A 0).pp.toRawPP) _
      congr 1
      funext b x
      exact ((j b).strand_self 0 x).symm)

end

variable (H : Fits T) {D : Desk t}

def carryBack (s : Recital D U) : Recital D T where
  generic X w :=
    RawPP.Hom.comp
      (strandPP (fun w => (T.S X w).genArrays) (fun a => (H a).flow ⟨2,Nat.prime_two⟩ X)
        (fun u w => gArrow _ _ (T.radS ⟨2,Nat.prime_two⟩ X u w)) (fun _ _ _ => rfl) w)
      (RawPP.Hom.comp
        (pullPP (gArrow _ _ (z.slot X).hom) (fun a => (z.grid a).gi X))
        (s.generic X 0))
  localAt p X w l h :=
    RawPP.Hom.comp
      (strandPP (fun w => (P.place p).redArrays l h (T.S X w))
        (fun a => (H a).away (Fit.spare_ne p) X l h)
        (fun u w => lArrow _ _ _ _ _ (T.radS (Fit.spare p) X u w)) (fun _ _ _ => rfl) w)
      (RawPP.Hom.comp
        (pullPP (lArrow (P.place p) l h _ _ (z.slot X).hom) (fun a => (z.grid a).ri p X l h))
        (s.localAt p X 0 l h))

section
variable (s : Recital D U)

theorem glyph_back {a} (x : D.F.pred a) :
    (z.carryBack H s).glyph x = (z.grid a).glyph (H a) (s.glyph x) := rfl

theorem glyph_zero {a} (x : D.F.pred a) (X) :
    (z.carryBack H s).glyph x X 0 = ((z.grid a).g X).pull (s.glyph x X 0) :=
  (z.grid a).zero (H a) (s.glyph x) X

theorem turning_back (p) {a} (x : (D.wheel p).pred a) :
    (z.carryBack H s).turning p x = (z.grid a).ink (H a) (s.turning p x) := rfl

theorem ink_back (p) {a} (x : D.S.pred a) :
    (z.carryBack H s).ink p x = (z.grid a).ink (H a) (s.ink p x) := rfl

theorem joint_zero (p) {a} (x : (D.wheel p).pred a) (X l h) :
    (z.carryBack H s).joint p x X 0 l h = ((z.grid a).r p X l h).pull (s.joint p x X 0 l h) :=
  (z.grid a).point (H a) (fun _ => s.joint p x) 0 _ _ _

theorem glyph_one (x : D.F.Single) (X) :
    (z.carryBack H s).glyph x X 0 = (z.g X).pull (s.glyph x X 0) := by
  rw [glyph_zero]
  unfold g
  rw [grid_one]
  rfl

theorem joint_one (p) (x : (D.wheel p).Single) (X l h) :
    (z.carryBack H s).joint p x X 0 l h = (z.r p X l h).pull (s.joint p x X 0 l h) := by
  rw [joint_zero]
  unfold r
  rw [grid_one]
  rfl

end

theorem rhythm {s : Recital D U} (h : s.Rhythm) (ht : T.mult = U.mult) :
    (z.carryBack H s).Rhythm := by
  constructor
  · intro X w a x
    change rk ((z.carryBack H s).glyph x X w) = _
    rw [glyph_back, rank, ht]
    exact h.generic X 0 x
  · intro p X w l r a x
    have V := (H a).places
    have e : (P.place p).len ((z.carryBack H s).joint p x X w l r).obj =
        (P.place p).len (s.joint p x X 0 l r).obj :=
      (z.grid a).length (H a) (fun _ => s.joint p x) 0 X w l r
    change rk ((z.carryBack H s).joint p x X w l r) = _
    rw [← len_rk V p, e, len_rk V, ht]
    exact h.joint p X 0 l r x

private theorem awayJoint {s : Recital D T} (sp : D.Spokes) (h : s.Rhythm)
    (warm : s.paint.Warm .full) (p) {a} (x : (D.wheel p).pred a)
    {q} (ne : q ≠ p.val) (X : t.Frame L) {l r} (lr : l ≤ r) :
    ((H a).away ne X l r).Carries (fun w => s.joint p x X w l r) := by
  intro u w uw
  revert x
  refine (sp p).closed (k := a) ?_ ?_
  · exact isClosed_eq ((cont_tor_push _).comp (h.cont_joint ..)) (h.cont_joint ..)
  intro e
  have k (w) : s.joint p (e.eval fun x => D.read p x.1 x.2) X w l r = s.paint.joint X w p l r e :=
    (s.localAt p X w l r).app_eval_term _ e
  dsimp only
  erw [k,k]
  exact warm.joint_flow H X p e ne lr uw

theorem widens (s : Recital D U) (ht : T.mult = U.mult) :
    s.Widens (z.carryBack H s) := by
  intro a x ε c
  rw [ht,glyph_back]
  exact (z.grid a).pays (H a)

theorem laws {s : Recital D U} (sp : D.Spokes) (h : s.Laws)
    (ht : T.mult = U.mult)
    (fix : ∀ {a} (x : D.F.pred a) (X : t.Frame L),
      Slot.Fixed (T.array a) X 0 (((z.grid a).g X).pull (s.glyph x X 0)))
    (back : ∀ {a} (x : D.H.pred a),
      ((z.carryBack H s).glyph (D.hf x)).Backed .full) :
    (z.carryBack H s).Laws := by
  have V := (H Mat.one).places
  have rhy := z.rhythm H (h.rhythm V) ht
  have pure {a} (x : D.F.pred a) : ((z.carryBack H s).glyph x).Pure .full :=
    (z.grid a).pure (H a) (h.warm.pure x) (fix x)
  have f (p) {a} (x : D.S.pred a) :
      ((z.carryBack H s).ink p x).For .full ((z.carryBack H s).glyph (D.sf x)) :=
    (z.grid a).for_ink (H a) (h.warm.for_ink p x) (pure _).stable
  have warm : (z.carryBack H s).paint.Warm .full := {
    pure := pure
    for_ink := f
    flat := fun p {a} x =>
      (z.grid a).flat (H a) (i := s.ink p (D.hs x))
        (f p (D.hs x)).toPure (h.warm.flat p x)
    cheap := fun x ε hε =>
      (h.warm.cheap x ε hε).imp fun _ hx => z.widens H s ht hx
    backed := back }
  exact {
    rank := fun x X w => rhy.generic X w x
    length := rhy.length V
    warm := warm
    turning := fun p {a} x =>
      (z.grid a).ink_pure (H a) (h.turning p x) (fun {_} ne j X {_ _} lr =>
        awayJoint H sp rhy warm p (D.turn p j x) ne X lr)
    switch := fun {p i u v x} c =>
      (z.grid Mat.one).splits (H Mat.one) (i := s.ink p u) (i' := s.ink p v)
        (x := s.glyph x) (f p u).toPure (f p v).toPure
        (pure x).stable (h.switch c) }

end Zipper
end OAI.NumberTheory.Langlands.GaloisReciprocity
