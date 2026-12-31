module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Scope

/-!
# Slowing down

Choose panelwise well speeds rational and in cone (strict on legs).
For planting they are actual room speeds; basin Jacobian
then matches the simplex in oscillator coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

namespace Twist

def tilt (n : ℕ) : ℝ := 1/2 + (1/2)/(n+1 : ℝ)

lemma flip : StrictAnti tilt := by
  intro n m h
  unfold tilt
  have h' : (n : ℝ)+1 < m+1 := add_lt_add_left (by exact_mod_cast h) _
  gcongr

variable {n : ℕ} {E Leg : Type} {P : Profile n E}

def slow (j : P.BoxIdx) : ℝ := tilt (Sum.elim Fin.val (fun _ => 0) j)

lemma rat (j : P.BoxIdx) : ∃ q : ℚ, slow j = q := by
  unfold slow tilt
  refine ⟨1/2 + (1/2)/(((Sum.elim Fin.val (fun _ => 0) j : ℕ) : ℚ)+1),?_⟩
  push_cast; rfl

lemma le (j : P.BoxIdx) : slow j ≤ 1 :=
  (flip.antitone (Nat.zero_le _)).trans_eq (by norm_num [tilt])

lemma lo (j : P.BoxIdx) : 1/2 < slow j := by
  unfold slow tilt
  exact lt_add_of_pos_right _ (by positivity)

lemma cut (p : Nat.Primes) (j j' : P.BoxIdx) : slow j < p * slow j' :=
  (le j).trans_lt (by
    have : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
    nlinarith [lo j'])

lemma native (p : Nat.Primes) : P.Native p slow :=
  ⟨fun _ => lt_trans (by norm_num) (lo _), fun _ => (flip (Nat.lt_succ_self _)).le,
    (cut p _ _).le⟩


variable (A : Arrangement n E Leg)

def pace (i : A.clock.Osc) : ℝ :=
  slow (A.profile.outIdx (A.panelEquiv.symm i.1))

lemma drop (p : Nat.Primes) :
    pace A ∈ A.clock.dropCone p (ClockData.Earlier A.order) := by
  refine ⟨fun _ => (native p).pos _,?_,fun _ _ _ _ => sub_pos.mpr (cut p _ _)⟩
  intro i j e k l
  have pw : A.order.Pairwise (fun i j => A.legEquiv.symm i < A.legEquiv.symm j) :=
    (A.order_pairwise _).mpr (fun _ _ h => by simpa)
  exact sub_pos.mpr (flip (Nat.succ_lt_succ (e.apply pw)))

lemma jac [Fintype Leg] :
    ∏ i, pace A i =
    ∏ j, slow (A.profile.outIdx j) ^ A.profile.panelDim j := by
  rw [Fintype.prod_sigma,← Equiv.prod_comp A.panelEquiv]
  simp [pace,A.panelDim_eq]

end Twist


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}


namespace Aperture

variable (h)

/-- Concrete ray slope. -/
def w : h.shape.Depths := fun _ => Twist.slow

def v : S.clock.Osc → ℝ :=
  Twist.pace (h.q.arr false)

lemma slow : Speed (h:=h) (w h) :=
  ⟨fun _ => Twist.native p, fun _ => Twist.rat, fun _ => Twist.le⟩

lemma width : Bandwidth (h:=h) (w h) (v h) := by
  refine ⟨?_,?_,(slow h).native⟩
  · rw [S.clock.card_osc,h.g.dim,Fintype.card_unit,mul_one]
  · symm; rw [Shape.Depths.jacobian,Fintype.prod_unique]
    exact (Twist.jac (h.q.arr false)).symm

lemma cone : v h ∈ (h.y h.j).cone (fun _ => false) p :=
  Twist.drop (h.q.arr false) p


lemma lower (i) : 1/2 ≤ v h i := (Twist.lo _).le

lemma native {C : ℝ} (cp : 0 < C) : (C • w h).Native := by
  intro i
  have n := (slow h).native i
  exact ⟨fun j => mul_pos cp (n.pos j), fun j => mul_le_mul_of_nonneg_left (n.leg j) cp.le,
    (mul_le_mul_of_nonneg_left n.cut cp.le).trans_eq (mul_left_comm ..)⟩

variable {h}

open FieldSetup Drift

/-- Placement specialized with false side. -/
abbrev Fits (m : Radial h) (i : u.I) (C : ℝ) (P : m.r.ι → SeedPatch (h.venue i) false) :=
  Drift.Tray.Placed (q:=h.venue i) (s:=false) (h:=h.legal.neutral false) m.r P C

lemma room {i} {m : Radial h} {C P} (g : Fits m i C P) (hq : (h.venue i).Ahead) :
    ∀ j, ∀ y ∈ (P j).room C (v h), m.aboard (w h) C i (poise y) := by
  intro j y hy
  exact ⟨y,rfl,j,(g.room hq (native h g.pos ()) (Radial.rate_le (slow h) g.pos)
    rfl).mp hy⟩

end Aperture
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
