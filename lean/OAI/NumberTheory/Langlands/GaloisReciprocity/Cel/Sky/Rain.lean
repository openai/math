module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Cloud
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Shelter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Result
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Rent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Slot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-! Pass to stabilized energy at one width. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {ι : Type} [LinearOrder ι] {M : WordKit}
  {l : Label K C} {D : Ports C} {A : Amp} {I : Finset ℤ} {n : ℕ}
  {X : Station K ι M} {T : M.Stabilization} {h : ℝ → Profile K → ℝ≥0∞}
  {E : (TimeGroup K → ℝ) → ℝ≥0∞}

private lemma window_bonus {S T : RankPP Mat} {V : S.Window} {W : T.Window}
    {f : S.Hom T} (c : V.Compat W f) (x y : S.pred Mat.one) :
    W.bonus (f x) (f y) = V.bonus x y := by
  obtain ⟨F,l,eq⟩ := c
  unfold RankPP.Window.bonus
  rw [← eq, ← eq, ← f.app_inf, ← eq, ← F.app_inf, l, l]

set_option backward.isDefEq.respectTransparency.types false in
lemma allow_bill (m : X.MDS) (b : X.Formula T h E)
    {i : ι} {J : Type} [Fintype J] {W : J → M.Window} {w : J → ℝ}
    (hn : 2 ≤ n) (pays : (X.gauge i).Pays w W)
    {f g : Profile K} (hf : (f ⊔ g).mass < stationSize n) :
    Allow E f g (∑ j, w j * bill X i n (W j) f g) := by
  apply allow_height b.affine hf
  let p : Pack := ⟨n, default⟩
  let put := T.put (X := stationWord n) p.wire.place
  have c (z : Profile K) : h (stationSize n) z =
      ENNReal.ofReal (stationSize n) * T.gauge (X.gauge i) (put (single X i n z)) := by
    simpa using! (b.cost i p hn 0 (by simp) z).symm
  have hd := stationSize_pos n
  have sl := single_slots m i n
  have beq : (∑ j, w j * bill X i n (W j) f g) = stationSize n *
      ∑ j, w j * (T.window (W j)).bonus (put (single X i n f)) (put (single X i n g)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [window_bonus (T.window_compat _ _), mul_left_comm]
    rfl
  rw [c, c, c, c, sl.sup, sl.inf hd hf.le, put.app_sup, put.app_inf,
    beq, ENNReal.ofReal_mul hd.le, ← mul_add, ← mul_add, ← mul_add]
  exact mul_le_mul_right (T.pays pays _ _) _

lemma Clouds.shelter [Nonempty ι] (c : Clouds l D X I A n)
    (mds : X.MDS) (b : X.Formula T h E) (hn : 2 ≤ n) :
    ∃ m, Shelters l D E I A n m := by
  let i := Classical.ofNonempty (α := ι)
  obtain ⟨_,c⟩ := c
  obtain ⟨W,m,c,_⟩ := c i
  rw [show (n : ℝ) = stationSize n by simp [stationSize, hn]]
  refine ⟨m, fun v hv => (c.law v hv).1, ?_⟩
  intro f g rf rg hf s hs
  apply (allow_bill mds b hn (c.pays s) hf).mono
  rw [← Finset.sum_attach]
  exact le_of_eq (Finset.sum_congr rfl fun v _ => by
    obtain ⟨hv,hf,hg⟩ := hs v v.property
    rw [(c.law v hv).2 f g hf hg rf rg])

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
