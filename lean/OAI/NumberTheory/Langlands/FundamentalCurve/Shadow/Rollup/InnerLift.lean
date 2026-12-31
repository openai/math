module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Collapse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Wired

/-!
# Transfer of local collapses through readers

If the automorphisms are inner by clear involutions, they descend to
any model read from generic streams. We check this produces collapses
compatible on total actions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac Classical

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P}

section
variable {R : Type} [Ring R] [Algebra k R] {x : R}

/-- Involutive inner automorphism. -/
def kick (hx : x*x=1) : R ≃ₐ[k] R where
  toFun y := x*y*x
  invFun y := x*y*x
  left_inv y := by
    dsimp
    simp only [mul_assoc, hx, mul_one]
    rw [← mul_assoc,hx,one_mul]
  right_inv y := by
    dsimp
    simp only [mul_assoc,hx,mul_one]
    rw [← mul_assoc,hx,one_mul]
  map_mul' a b := by
    simp only [mul_assoc]
    rw [← mul_assoc x x,hx,one_mul]
  map_add' a b := by rw [mul_add,add_mul]
  commutes' a := by rw [← Algebra.commutes,mul_assoc,hx,mul_one]
end

variable {I : Set P.I} {w : W.Live} {F : W.Frame d}
  {m : Model k P}

namespace Collapse

/-- All the local automorphisms are inner by clear involutions. -/
def Inner (c : Collapse I w d) (F : W.Frame d) : Prop :=
  ∀ (j : Socket I w) s,
    ∃ (u : P.Word) (v : Mor u.obj u.obj) (h : F.put u v * F.put u v = 1),
      W.score.Clear v ∧ c.atWord j s = kick h

variable {c : Collapse I w d}

/-- Transfer to a reader. -/
theorem Inner.lift (h : c.Inner F) (R : F.Reader m) :
    ∃ c' : Collapse I w m,
      ∀ j p hp, ∀ ⦃f x⦄, R.rep f x →
        R.rep (fun i => c.total j p hp (f i)) (c'.total j p hp x) := by
  have get (j : Socket I w) s :
      ∃ e : m.R ≃ₐ[k] m.R,
        (∀ ⦃f x⦄, R.rep f x → R.rep (fun i => c.atWord j s (f i)) (e x)) ∧
        (∀ ⦃f x⦄, R.rep f x → R.rep (fun i => (c.atWord j s).symm (f i)) (e.symm x)) := by
    obtain ⟨u,v,hv,vc,eq⟩ := h j s
    obtain ⟨x,hx⟩ := R.clear u v vc
    have sq : x*x=1 := by
      apply R.unique (R.mul hx hx)
      convert R.scalar 1 using 1
      · ext; simp [hv]
      · rw [map_one]
    rw [eq]
    exact ⟨kick sq, fun _ _ hf => R.mul (R.mul hx hf) hx, fun _ _ hf => R.mul (R.mul hx hf) hx⟩
  choose e he he' using get
  let c' : Collapse I w m := {
    atWord := e
    coh j {t _} hx ht s hs := by
      obtain ⟨f,hf,supp⟩ := R.word.mp hx
      apply R.unique (he j s hf)
      convert he j t hf using 1
      exact funext fun i => c.coh j (supp i) ht s hs
    supp j {_ _} hx hs :=
      let ⟨_,hf,supp⟩ := R.word.mp hx
      R.word.mpr ⟨_, he j _ hf, fun i => c.supp j (supp i) hs⟩
    away j {_ _} hx hs off := by
      obtain ⟨_,hf,supp⟩ := R.word.mp hx
      apply R.unique (he j _ hf)
      convert hf using 1
      exact funext fun i => c.away j (supp i) hs off
    back j {_ _} hx s ht :=
      let ⟨_,hf,supp⟩ := R.word.mp hx
      R.word.mpr ⟨_, he' j _ hf, fun i => c.back j (supp i) s ht⟩
    move p hp j j' hj s x := by
      obtain ⟨_,hx⟩ := m.cover x
      obtain ⟨_,hf,-⟩ := R.word.mp hx
      apply R.unique (R.move (he j s hf) p)
      convert he j' _ (R.move hf p) using 1
      exact funext fun i => c.move p hp j j' hj s _
  }
  refine ⟨c',fun j p hp f x hf => ?_⟩
  obtain ⟨s,supp⟩ := R.bound hf
  rw [c'.total_eq j p hp (R.word.mpr ⟨_,hf,supp⟩)]
  convert he j _ (R.move hf p) using 1
  exact funext fun i => c.total_eq j p hp (supp i)
