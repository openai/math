module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Signal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Air

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

private lemma clear_cuts {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
    {A : Type} [CommRing A] {z : A} {x : P.VertexData A}
    (reg : IsRegular z) (cuts : ∀ i, z ∣ a.cutters x.input i) :
    Cleared a z x where
  reg := reg
  dvd b i j := by
    have c0 : a.cutters (x.input.map (coin z).pay) = 0 := by
      funext i
      rw [← a.map_cutters]
      exact ((coin z).ker _).mpr (cuts i)
    have hb := (a.cutters_iff_test _).mp c0 b
    have : (coin z).pay.mapMatrix (b.val.test z x.input) = 0 := by
      rw [b.val.map_test, Token.cost, hb]
    exact ((coin z).ker _).mp (congrArg (fun m => m i j) this)

variable {n : ℕ+} (L : c.Latch T n)

private lemma cap : Clip.Cap L.M.param L.cloak.e n := by
  intro A x
  have : L.cloak.e.ideal.val x * L.cloak.b.ideal.val x ≤ L.cloak.e.ideal.val x :=
    Ideal.mul_le_left
  rw [L.cloak.mul] at this
  exact this (Ideal.mem_span_singleton_self _)

private lemma high (h : L.Tells) : (n : ℕ)+n ≤ L.level := by
  have hp : 2 ≤ R.p := (Fact.out : R.p.Prime).two_le
  have aux (k : ℕ) : k+k ≤ R.p^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      refine le_trans ?_ (Nat.mul_le_mul_left _ hp)
      by_cases hz : k = 0
      · simp [hz]
      · omega
  exact (aux n).trans ((Nat.le_succ _).trans h.1)

private lemma lower (l : ℕ∞) :
    (JetRing.of.comp JetRing.topEquiv.symm.toRingHom : R.Jet ⊤ A →+* R.Jet l A) =
      JetRing.lower le_top := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x,rfl⟩ := JetRing.topEquiv.surjective x
  exact (congrArg JetRing.of (JetRing.topEquiv.symm_apply_apply x)).trans
    (JetRing.lower_of _ x).symm

open Witt.Peel

lemma medium_latch (h : L.Tells) (solid : T.Solid) :
    Medium c L.M L.cloak.e n where
  pos := n.pos
  solid := solid
  high := high L h
  cap := cap L
  clear {A} _ x d hr y hy := by
    have hdvd : d.r ∣ frequency c L.M x ^ (n : ℕ) :=
      (Ideal.mem_span_singleton.mp (hr (cap L x))).trans (pow_dvd_pow_of_dvd dvd_frequency _)
    let m := Matrices.map JetRing.topEquiv.symm.toRingHom y
    have em : Matrices.map JetRing.of m = (L.M.map.app x).2 :=
      (congrArg (fun g => Matrices.map g y) (lower L.level)).trans hy
    let t := (L.M.map.app x).1
    have surj : Function.Surjective (core.proj R.p A) :=
      ((forget (CommAlgCat R.k)).mapIso (asIso (core.proj R.p A))).toEquiv.surjective
    obtain ⟨r,e⟩ := surj d.r
    apply clear_cuts (d.reg_bar _ _ hdvd)
    intro i
    obtain ⟨q,v,eq⟩ := (h.lift x t m (Prod.ext rfl em.symm) r (by rw [e]; exact hr)).2 i
    let f := (core.proj R.p A).hom.toRingHom
    let g := d.pay.comp (WittVector.map f)
    have ef : f (c.tau T t) = frequency c L.M x := T.map_eval _ _ _
    have e' : f r = d.r := e
    change _ ∣ c.chisel (Matrices.map g m) i
    rw [←c.map_chisel, eq, map_add, map_mul, map_mul]
    have zgap : g (gap (c.tau T t) R.p) = d.bar (frequency c L.M x) := by
      unfold g gap
      rw [RingHom.comp_apply, map_sub, WittVector.map_teichmuller, ef, map_natCast]
      rfl
    have zr : g (WittVector.teichmuller R.p r) = 0 := by
      unfold g
      rw [RingHom.comp_apply, WittVector.map_teichmuller, e']
      exact d.fund.cost
    rw [zgap, zr, zero_mul, add_zero]
    exact dvd_mul_right ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
