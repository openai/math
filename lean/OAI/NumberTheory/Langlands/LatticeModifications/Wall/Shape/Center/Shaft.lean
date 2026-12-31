module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Margin
public import OAI.NumberTheory.Langlands.AG.Wing.Stoop
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! # Tilted cutters along a frame change -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R} (c : S.Center) {T : Trait S}
  {n : ℕ+} {l : ℕ} {A B : R.Alg}

/- Work over the perfect cores: all chisel and nib computations take place there.
   Discrepancy estimates transfer when the core identifies with the test ring. -/

section

variable [Fintype c.a.Cells]

open QC

set_option backward.isDefEq.respectTransparency.types false in
lemma ink_comb_core (sz : R.p^(n : ℕ) + 1 ≤ l)
    (hT : T.Clips n) (t : R.Coord A) (x : S.atlas l A) {a : S.Actor l A}
    (h : a.Fits (T.input.app t)) (i : Option c.a.Cells) :
    ∃ m : Option c.a.Cells → R.Coord A, (i ≠ none → m none = 0) ∧
      ∀ ⦃B : R.Alg⦄ (f : A ⟶ B) (d : R.Coord B),
      let t' := core.map R.p f t
      let x' := (S.atlas l).map f x
      let y' := (S.atlas l).map f (h.act x)
      (∀ j, d ∣ c.ink T n l t' x' j) →
        t' * d ∣
          c.ink T n l t' y' i -
          ∑ j, core.map R.p f (m j) * c.ink T n l t' x' j := by
  have pos : 0 < (l : ℕ∞) := by exact_mod_cast (by omega : 0 < l)
  cases i with
  | none =>
    refine ⟨fun j => j.elim 1 (fun _ => 0), fun h => (h rfl).elim, ?_⟩
    intros
    simp [Fintype.sum_option, ink]
  | some i =>
    obtain ⟨m,e⟩ := c.enclose hT t (c.chisel (h.act x) i) (c.chisel x) fun φ hz hx => by
      rw [c.map_chisel]
      refine congrFun ((c.chisel_erase h (Shape.twist ..) x φ hz).mpr ?_) i
      funext j
      rw [← c.map_chisel]
      exact hx j
    let r j := JetRing.residue pos (m j)
    refine ⟨fun j => j.elim 0 r, fun _ => rfl, ?_⟩
    intro B f d t' x' y' hd
    simp only [Fintype.sum_option,Option.elim_none,map_zero,zero_mul,zero_add]
    have em (j) : core.map R.p f ((some j).elim 0 r) =
        JetRing.residue pos (R.jetMap l f (m j)) :=
      (JetRing.residue_map ..).symm

    simp_rw [em]
    have ey := c.map_margin t f e
    rw [map_sub,map_sum,c.map_chisel] at ey
    simp only [map_mul,c.map_chisel] at ey
    exact c.nib_margin t' d (hd none) pos (by exact_mod_cast sz) ey (fun j => hd (some j))

end

open QC

def wick (S : Shape R) (l : ℕ) : (unit (Layer.plain S l).space).Sec where
  eval x := core.proj R.p _ x.1
  naturality := by
    rintro A B x _ f rfl
    exact (congrArg (fun h => h.hom x.1) (core.map_proj R.p f)).symm

lemma ink_comb [Fintype c.a.Cells] (sz : R.p^(n : ℕ) + 1 ≤ l)
    (hT : T.Clips n) (a : ((Layer.plain S l).reframe T).gd.arr A) (i) :
    ∃ m : Option c.a.Cells → A, (i ≠ none → m none = 0) ∧
      ∀ ⦃B : R.Alg⦄ [PerfectRing B R.p] (f : A ⟶ B),
      let G := ((Layer.plain S l).reframe T).gd
      let x := G.src.app (G.arr.map f a)
      let y := G.tgt.app (G.arr.map f a)
      ∀ d : B, (c.pen T n l).ideal.val x ≤ Ideal.span {d} →
        ((wick S l).eval x : B) * d ∣
          (c.pen T n l).eval i y -
          ∑ j, f (m j) * (c.pen T n l).eval j x := by
  obtain ⟨m,e,h⟩ := c.ink_comb_core sz hT a.src.1 a.src.2 a.fits i
  refine ⟨fun j => core.proj R.p A (m j), fun hi => by dsimp only; rw [e hi]; exact map_zero (core.proj R.p A).hom, ?_⟩
  intro B _ f G x y d hd
  let z := (Layer.plain S l).space.map f (G.tgt.app a)
  have ey : y = z := G.tgt.naturality f a
  rw [ey]

  let u := core.proj R.p B
  let v := inv u
  have uv (s) : u (v s) = s := congrArg (fun g => g.hom s) (IsIso.inv_hom_id u)
  have vu (s) : v (u s) = s := congrArg (fun g => g.hom s) (IsIso.hom_inv_id u)
  have h0 (j) : v d ∣ c.ink T n l x.1 x.2 j := by
    erw [← vu (c.ink ..)]
    exact map_dvd v.hom
      (Ideal.mem_span_singleton.mp (hd ((c.pen T n l).mem_eval x j)))
  have mm (j) : f (core.proj R.p A (m j)) = u (core.map R.p f (m j)) :=
    congrArg (fun g => g.hom (m j)) (core.map_proj R.p f).symm
  have w := map_dvd (ConcreteCategory.hom u) (h f (v d) h0)
  rw [map_mul,uv,map_sub,map_sum] at w
  simp_rw [map_mul] at w
  simp_rw [mm]
  exact w

lemma pen_stoop [IdealTestAPI R.k R.p] (sz : R.p^(n : ℕ) + 1 ≤ l)
    (hT : T.Clips n) (ha : IsAffine ((Layer.plain S l).reframe T).gd.arr)
    (pos : 0 < (l : ℕ∞)) :
    ((Layer.plain S l).reframe T).gd.Surcharge (c.pen T n l).ideal ∧
    (c.blaze T n l pos).Ramp ((Layer.plain S l).reframe T).gd := by
  obtain ⟨C,⟨e⟩⟩ := ha
  apply (c.blaze T n l pos).stoop e (wick S l)
  · exact Sec.ext fun _ _ => map_zero (core.proj R.p _).hom
  · intro A x
    refine ⟨n,?_⟩
    change (core.proj R.p A).hom x.1 ^ (n:ℕ) ∈ _
    erw [← map_pow]
    exact (c.pen T n l).mem_eval x none
  · intro _ i
    obtain ⟨m,-,h⟩ := c.ink_comb sz hT (e.hom.app (𝟙 _)) i
    exact ⟨m,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
