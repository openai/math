module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetRing.Nib
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Solid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
public import OAI.NumberTheory.Langlands.AG.Wing.Fire

/-! # Total cutter model over the plain layer -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG QC _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
  (c : S.Center) (T : Trait S) {A B : R.Alg}
  (n : ℕ+) (l : ℕ)

def tau (t : R.Coord A) : R.Coord A :=
  T.input.app t c.peg

lemma tau_zero : c.tau T (0 : R.Coord A) = 0 := by rw [tau,T.input_zero]; rfl

lemma tau_map (t : R.Coord A) (f : A ⟶ B) :
    c.tau T (core.map R.p f t) = core.map R.p f (c.tau T t) :=
  congrFun (T.input.naturality f t) c.peg

lemma dvd_tau (t : R.Coord A) : t ∣ c.tau T t := by
  let q := T.q c.peg
  have h : Polynomial.X ∣ q :=
    Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact T.vanishes _)
  have h' := map_dvd (Polynomial.aeval t) h
  rwa [Polynomial.aeval_X] at h'

lemma shot_tau (t : R.Coord A) :
    t ^ (n : ℕ) ∣ c.tau T t ^ (R.p^(n : ℕ)) :=
  (pow_dvd_pow_of_dvd (c.dvd_tau T t) (n : ℕ)).trans (pow_dvd_pow _
    (Nat.lt_pow_self (Fact.out : R.p.Prime).one_lt).le)

def ink (t : R.Coord A) (x : S.atlas l A) : Option c.a.Cells → R.Coord A
  | none => t ^ (n : ℕ)
  | some i => JetRing.nib (c.tau T t) n (c.chisel x i)

lemma ink_map (t : R.Coord A) (x : S.atlas l A) (f : A ⟶ B) (i) :
    core.map R.p f (c.ink T n l t x i) =
      c.ink T n l (core.map R.p f t) ((S.atlas l).map f x) i := by
  cases i with
  | none => exact map_pow _ _ _
  | some i =>
    rw [ink, ink, c.tau_map T]
    change (core.map R.p f).hom.toRingHom _ = _
    rw [JetRing.map_nib]
    exact congrArg _ (c.map_chisel x (R.jetMap l f) i)

lemma ink_zero_none (x : S.atlas l A) : c.ink T n l 0 x none = 0 :=
  zero_pow n.2.ne'

lemma ink_zero_some (pos : 0 < (l : ℕ∞)) (x : S.atlas l A) (i) :
    c.ink T n l 0 x (some i) = ((c.seed pos).x i).eval (A := R.Coord A) x := by
  rw [ink,tau_zero, JetRing.nib_zero _ _ pos]
  exact c.map_chisel x _ i


lemma ink_lower {l m : ℕ} (hl : R.p^(n : ℕ) + 1 ≤ l) (g : (l : ℕ∞) ≤ m)
    (t : R.Coord A) (x : S.atlas m A) (i) :
    c.ink T n l t ((S.forget g).app x) i = c.ink T n m t x i := by
  cases i with
  | none => rfl
  | some i =>
    have e : c.chisel ((S.forget g).app x) i = JetRing.lower g (c.chisel x i) :=
      (c.map_chisel x _ i).symm
    rw [ink,ink,e]
    exact JetRing.nib_lower _ (by exact_mod_cast hl) _ _

/-- Family of equations over the plain layer. -/
def pen : AG.Wing.Stem (Layer.plain S l).space (Option c.a.Cells) where
  x i := {
    eval x := core.proj R.p _ (c.ink T n l x.1 x.2 i)
    naturality := by
      rintro C D x _ f rfl
      exact (congrArg (fun h => h.hom (c.ink T n l x.1 x.2 i)) (core.map_proj R.p f)).symm.trans
        (congrArg (core.proj R.p _).hom (c.ink_map T n l x.1 x.2 f i)) }

def sun (S : Shape R) (l : ℕ) :
    (S.table l).perfection R.p ⟶ (Layer.plain S l).space where
  app x := ((0 : R.Coord _),(inv (S.script l)).app x)
  naturality f x := Prod.ext (map_zero (core.map R.p f).hom).symm ((inv (S.script l)).naturality f x)

def blaze (pos : 0 < (l : ℕ∞)) : AG.Wing.Fire R.p (c.seed pos) (Layer.plain S l).space where
  w := c.pen T n l
  sp := sun S l

  none_sp := Sec.ext fun _ x => (congrArg (core.proj R.p _).hom
    (c.ink_zero_none T n l ((inv (S.script l)).app x))).trans (map_zero _)
  some_sp i := Sec.ext fun C x => by
    let y := (inv (S.script l)).app x
    apply (congrArg (core.proj R.p _).hom (c.ink_zero_some T n l pos y i)).trans
    apply ((c.seed pos).x i).naturality (core.proj R.p C)
    have e : (S.script l).app y = x := congrArg (·.app x) (IsIso.inv_hom_id (S.script l))
    exact congrArg (Space.perfection.proj R.p _).app e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
