module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Dial.Thermal
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.IndoorTeam

/-!
# Joint test on actors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y Z : Badges}
  {R ε δ : ℝ}

lemma Dial.headroom (d : Dial) (hR : 0 < R) (he : 0 < ε) (hd : 0 < δ) {u} (hu : 0 < u) :
    Stove.Headroom (some (d.tune.tol R ε δ * u)) (d.offset R ε * d.tolerance R ε δ * u) :=
  .inr ⟨_,rfl,mul_nonneg (d.room_pos hR he hd).le hu.le,
    mul_lt_mul_of_pos_right (d.room_lt hR he hd) hu⟩

-- For conditions occurring inside the eventual quantifier.
private lemma wait {P : Prop} {Q : I → Prop} (h : P → ∀ᶠ i in U.f, Q i) :
    ∀ᶠ i in U.f, P → Q i := by
  by_cases k : P
  · exact (h k).mono fun _ u _ => u
  · exact .of_forall fun _ g => (k g).elim

namespace Baked

variable (b : Baked U S d r p v)
include b

lemma mild (he : 0 < ε) (x : Used S X) :
    ∀ᶠ i in U.f, (p i).Mild X (ε/4) (scale r X i) :=
  U.eventually_bind.mp (Cap.bound (b.tiny x) (fun _ => scale_pos _) (by positivity))

lemma quiet (hR : 0 < R) (he : 0 < ε) (y : Used S Y)
    (q : Load S X Y) (hy : UpTo (2*R) Y) :
    ∀ᶠ i in U.f, (p i).Quiet Y (ε/4) (scale r X i) (d.offset R ε) := by
  filter_upwards [q.scale_eq b.rise,b.mild he y,
    U.eventually_bind.mp (b.steam.bound (by positivity) y hy)] with i eq m z
  rw [← eq]
  refine ⟨m,z.mono fun _ hr => ?_⟩
  apply (mul_le_mul_of_nonneg_left ((div_le_iff₀ (unit_pos ..)).mp hr)
    (d.offset_pos _ he).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (d.offset_fits ..) (unit_pos ..).le

omit b in
private lemma four (ε z : ℝ) : ε*z = 4*(ε/4)*z := by ring

lemma joint [Mirror.MirrorKit] [SemiRotorKit.{0,0}] [RotorKit.{0,0}] :
    Joint U S d.tune r (fun i => (p i).G.counter) (fun i => (p i).g.book) := by
  constructor
  · intro R ε δ hR he hd X Y x y disj lag up fat
    have pos : 0 < ε/4 := by positivity
    have z : Used S (X ∪ Y) := .inr (multi_union x y)
    filter_upwards [b.burns,b.mild he (.inr x),b.quiet hR he z (.one x.sub y.sub lag)
      (fun i => (up i).trans (by linarith)),
      U.eventually_bind.mp (b.steam.trim hR pos hd x y disj lag up fat)] with i hb m q w
    rw [four ε]
    exact hb.single (.inr x) (.inr y) z disj
      (d.offset_pos _ he).le (d.offset_lt ..) (d.tolerance_pos hR he hd).le
      (d.headroom hR he hd (unit_pos ..)) m q w
  · intro R ε δ hR he hd n hn X y z h up
    have pos : 0 < ε/4 := by positivity
    have n' : d.count R (ε/4) δ < n := hn
    have x : Used S X := .inr h.total
    have w := b.steam.bank hR pos hd n n'.le _ _ _ h up
    filter_upwards [b.burns,eventually_all.mpr fun j => b.mild he (.inr (h.left j)),
      b.quiet hR he x (.refl x.sub) (fun i => (up i).trans (by linarith)),
      wait (P := ∀ j, Balanced (z j)) fun f => U.eventually_bind.mp (w _ (.inl ⟨rfl,f⟩)),
      wait (P := ∀ j, Fat δ (z j)) fun f => U.eventually_bind.mp (w _ (.inr ⟨rfl,f⟩))] with i hb m q w₀ w₁
    rintro t (⟨rfl,f⟩|⟨rfl,f⟩)
    · rw [four ε]
      exact hb.row h (d.offset_pos _ he).le (d.offset_lt ..)
        le_rfl (by omega) pos.le (.inl ⟨rfl,by simp⟩) m q (w₀ f)
    · rw [four ε]
      exact hb.row h (d.offset_pos _ he).le (d.offset_lt ..)
        (d.tolerance_pos hR he hd).le (by omega) pos.le (d.headroom hR he hd (unit_pos ..)) m q (w₁ f)

end Baked
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
