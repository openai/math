module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
public import OAI.NumberTheory.Langlands.RankHom

/-!
# Reflecting captures through a spectator

For a fixed candidate `K`, strong and optimally sized, it suffices
to check captures in some reflected job admitting good witnesses.
The reflection and its witness need only be available separately
at each desired accuracy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PointJob

open CategoryTheory.Langlands

open Filter
open scoped Ac

section

variable [GenericSeed.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

structure Mirror (V W : FB C) where
  ray : Sb (gen C V) → Sb (gen C W)
  see (h : ℝ) : RankHom (Sb (win h V)) (Sb (win h W))

variable {V W : FB C} (m : Mirror V W)

structure Mirror.Shines : Prop where
  weight (h) : (m.see h).scale = 1
  red (h K) : m.see h (genRed h K) = genRed h (m.ray K)
  tau (h s) : m.see h (Tau.tau s _).ker = (Tau.tau s _).ker

lemma Mirror.Shines.bid_eq {m : Mirror V W} [DecidableEq (Sb (gen C W))]
    (h : m.Shines) (s) (H) :
    bid H (s.image m.ray) = m.see H (bid H s) := by
  simp [bid, Finset.sup_image, map_finset_sup, Function.comp_def, h.red]

end

variable {I : Type} [GenericSeed.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {V W : ∀ i, FB (C i)}
  {P : PointJob C V} {U : UFrame I} {j : ℝ}
  {K : ∀ i, Sb (gen _ (V i))}

def reflect (P : PointJob C V) (m : ∀ i, Mirror (V i) (W i)) : PointJob C W where
  mass := P.mass
  unit := P.unit
  r := P.r
  box i d := (m i).ray '' P.box i d

lemma Offers.reflect (m : ∀ i, Mirror (V i) (W i))
    {i} [DecidableEq (Sb (gen _ (W i)))] {D B s}
    (h : P.Offers i D B s) (p : 0 < P.mass i) :
    (P.reflect m).Offers i D B (s.image (m i).ray) :=
  ⟨by rw [Finset.coe_image]; exact Set.image_mono h.1, le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) p.le) h.2⟩

variable {m : ∀ i, Mirror (V i) (W i)}

lemma Strong.reflect (k : P.Strong U j K) (h : ∀ᶠ i in U.f, (m i).Shines) :
    (P.reflect m).Strong U j (fun i => (m i).ray (K i)) := by
  intro ε he
  filter_upwards [k ε he,h] with i ki hi
  filter_upwards [ki] with D ki
  rintro _ ⟨s,hs,rfl⟩
  rw [← hi.red, ← hi.red, RankHom.gap_apply, hi.weight, one_mul]
  exact ki _ hs

lemma Full.reflect (f : P.Full U j) (p : P.Positive U)
    (h : ∀ᶠ i in U.f, (m i).Shines) : (P.reflect m).Full U j := by
  classical
  intro ε he
  obtain ⟨b,hb,bj,B,hB,H⟩ := f ε he
  refine ⟨b,hb,bj,B,hB,?_⟩
  filter_upwards [H,h,p] with i Hi hi pi
  filter_upwards [Hi] with D HD
  obtain ⟨s,hs,r⟩ := HD
  refine ⟨_, hs.reflect m pi.1, ?_⟩
  rw [hi.bid_eq, ← hi.tau, ← InfHomClass.map_inf, RankHom.rk_apply, hi.weight, one_mul]
  exact r

lemma Captures.of_reflect {η} (k : (P.reflect m).Captures U j (fun i => (m i).ray (K i)) η)
    (p : P.Positive U) (h : ∀ᶠ i in U.f, (m i).Shines) : P.Captures U j K η := by
  classical
  intro b hb B hB ε he
  filter_upwards [k b hb B hB ε he,h,p] with i ki hi pi D hD s hs
  have d := ki D hD _ (hs.reflect m pi.1)
  rw [hi.bid_eq, ← hi.red, RankHom.gap_apply, hi.weight, one_mul] at d
  exact d

def Silver (P : PointJob C V) (U : UFrame I) (j η : ℝ) : Prop :=
  ∃ (W : ∀ i, FB (C i)) (m : ∀ i, Mirror (V i) (W i)),
    (∀ᶠ i in U.f, (m i).Shines) ∧
    ∃ L, (P.reflect m).Strong U j L ∧ (P.reflect m).Small U j L η ∧
      (P.reflect m).Captures U j L η

lemma of_silver (h : ∀ η > 0, P.Silver U j η)
    (f : P.Full U j) (p : P.Positive U) (hj : 0 < j)
    (k : P.Strong U j K) (s : P.Small U j K 0) : P.JetCert U j K where
  rank := k.deep.rank f s p
  captures := by
    intro b hb B hB ε he
    let η := ε/4/j
    obtain ⟨_,_,m,_,k',s',c'⟩ := h η (by unfold η; positivity)
    have n := k'.deep.near (k.reflect m).deep (f.reflect p m) s'
    have c := Captures.of_reflect (c'.transfer n hj) p m
    rw [show 0 * j + ε = (η+η)*j + ε/2 by unfold η; field_simp; ring]
    exact c b hb B hB _ (by positivity)

end OAI.NumberTheory.Langlands.LatticeModifications.PointJob
