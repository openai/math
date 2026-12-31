module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.GradeValid
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pairing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bow
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Vacancy through wings

The kernel and cokernel costs in a vacancy test scale exactly through
a spectator word, when splitting works on the wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open Supply
open scoped Ac

variable {I : Type} {M : Machine I}

private theorem unit_shift {N : Ac} [Tensor N] (X Y : N) :
    (tRUnit (X ⊗ₒ Y)).inv ≫ₐ (tAssoc X Y _).hom = X ◁ₐ (tRUnit Y).inv := by
  apply (tRUnit _).hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq, ← tAssoc_tRUnit, Mor.seq_assoc, ← wl_seq, IsoA.hom_inv]
  simp

/-- Inserting on the right. -/
theorem spectator_put {A B C Y D E : Tokens}
    (c : CatWords A B C) (d : CatWords B Y D)
    (e : CatWords C Y E) (e' : CatWords A D E)
    (i : I) (g : EntryCoin M i Y) :
    (M.bench i).F.map ((M.book i).mul A B C) ≫ₐ put M i C Y E g =
      (M.bench i).A.wl (M.V i A) (put M i B Y D g) ≫ₐ
        (M.bench i).F.map ((M.book i).mul A D E) := by
  have v : (M.book i).Valid E := grade_valid (M.R i) E
  unfold put
  rw [← raₐ% AF.map_seq, tRUnit_inv_nat, raₐ% AF.map_seq,
    ← raₐ% Active.wl_natural, ← AF.map_seq, v.assoc c e d e' le_rfl, AF.map_seq,
    raₐ% Active.wl_assoc]
  rw [← raₐ% AF.map_seq, unit_shift]
  rw [AF.map_seq, Active.wl_seq, Active.wl_seq, Active.wl_passive, Active.wl_passive,
    Mor.seq_assoc, Mor.seq_assoc]

namespace Lamp

variable {B : Bench} (p : Lamp B)
section
variable {X Y X' Y' : p.C} {f : Mor X Y} {f' : Mor X' Y'} {a : Mor X X'} {b : Mor Y Y'}

theorem vacancy_ker_le (ha : a.Monic) (e : f ≫ₐ b = a ≫ₐ f') :
    p.ν f.ker.obj ≤ p.ν f'.ker.obj := by
  have z : f.ker.incl ≫ₐ a ≫ₐ f' = 0 := by
    rw [← e, ← Mor.seq_assoc, f.exact_ker.seq_eq_zero, Mor.zero_seq]
  rw [← Mor.seq_assoc] at z
  refine p.ν_monic (f := f'.exact_ker.lift f'.ker.incl_monic _ z)
    (Mor.Monic.of_seq (g := f'.ker.incl) ?_)
  rw [ExactA.lift_seq]
  exact f.ker.incl_monic.seq ha

theorem vacancy_coker_le (hb : b.Epic) (e : f ≫ₐ b = a ≫ₐ f') :
    p.ν f'.range.quot ≤ p.ν f.range.quot := by
  have z : f ≫ₐ b ≫ₐ f'.range.proj = 0 := by
    rw [← Mor.seq_assoc, e, Mor.seq_assoc, f'.exact_range.seq_eq_zero, Mor.seq_zero]
  refine p.ν_epic (f := f.exact_range.desc f.range.proj_epic _ z)
    (Mor.Epic.of_seq (f := f.range.proj) ?_)
  rw [ExactA.seq_desc]
  exact hb.seq f'.range.proj_epic

theorem vacancy_iso (ha : a.IsIso) (hb : b.IsIso) (e : f ≫ₐ b = a ≫ₐ f') :
    p.ν f.ker.obj = p.ν f'.ker.obj ∧ p.ν f.range.quot = p.ν f'.range.quot :=
  let e' := IsoA.inv_natural (e := ha.iso) (e' := hb.iso) e
  ⟨(p.vacancy_ker_le ha.monic e).antisymm (p.vacancy_ker_le ha.iso.inv_monic e'),
   (p.vacancy_coker_le hb.iso.inv_epic e').antisymm (p.vacancy_coker_le hb.epic e)⟩

theorem vacancy_range (f : Mor X Y) :
    p.ν f.range.obj = p.factor * ((len p.C).rk f - (len p.C).rk (f ≫ₐ p.τ.app _)) := by
  let t : Mor f.range.obj f.range.obj := p.τ.app f.range.obj
  have k : f ≫ₐ p.τ.app _ =
      f.factor ≫ₐ t ≫ₐ f.range.incl :=
    calc
      _ = f.factor ≫ₐ f.range.incl ≫ₐ p.τ.app _ := by rw [← Mor.seq_assoc, f.factor_incl]
      _ = _ := congrArg (f.factor ≫ₐ ·) (p.τ.natural f.range.incl)
  rw [k, Length.rk_epic_seq _ f.factor_epic, Length.rk_seq_monic _ _ f.range.incl_monic]
  exact p.film.cost _

end

variable {X Y Z : B.N}

theorem vacancy_range_wr (k : p.Good) (f : Mor (p.eval X) (p.eval Y)) (T : B.N) :
    p.ν (p.eye.active.wr f T).range.obj = p.ν f.range.obj * B.rank T := by
  rw [p.vacancy_range, p.vacancy_range, k.wr Y T, ← Active.wr_seq, p.eye.rk_wr,
    p.eye.rk_wr, ← sub_mul, mul_assoc]

theorem exact_of_wires_wr {f : Mor (p.eval X) (p.eval Y)} {g : Mor (p.eval Y) (p.eval Z)}
    (e : ExactA f g) (T : B.N) :
    ExactA (p.eye.active.wr f T) (p.eye.active.wr g T) := by
  apply (len_faithful p.C).exact_of_rk_add
  · rw [← Active.wr_seq, e.seq_eq_zero, Active.wr_zero]
  · rw [p.eye.rk_wr, p.eye.rk_wr, ← add_mul, (len p.C).rk_add e,
      p.eye.len_eval, p.eye.len_eval, B.rank_tensor, mul_assoc]

theorem vacancy_ker_wr (k : p.Good) (f : Mor (p.eval X) (p.eval Y)) (T : B.N) :
    p.ν (p.eye.active.wr f T).ker.obj = p.ν f.ker.obj * B.rank T := by
  obtain ⟨g, e⟩ := k.rich.columns f.ker f.ker.incl
  let z := (ExactA.iff_range (g := f)).mpr (e.trans f.ker.range_incl)
  rw [← (p.exact_of_wires_wr z T).range, p.vacancy_range_wr k, z.range]

theorem vacancy_coker_wr (k : p.Good) (f : Mor (p.eval X) (p.eval Y)) (T : B.N) :
    p.ν (p.eye.active.wr f T).range.quot = p.ν f.range.quot * B.rank T := by
  obtain ⟨g, e⟩ := k.rich.rows f.range f.range.proj
  let z := (ExactA.iff_range (f := f)).mpr (e.trans f.range.ker_proj).symm
  rw [z.range, (p.exact_of_wires_wr z T).range, p.ν_iso (Mor.quotKerIsoRange _),
    p.vacancy_range_wr k, ← p.ν_iso (Mor.quotKerIsoRange _)]

theorem vacancy_wl (k : p.Good) (f : Mor (p.eval X) (p.eval Y)) (T : B.N) :
    p.ν (p.eye.active.wl T f).ker.obj = p.ν f.ker.obj * B.rank T ∧
    p.ν (p.eye.active.wl T f).range.quot = p.ν f.range.quot * B.rank T := by
  rw [← p.vacancy_ker_wr k, ← p.vacancy_coker_wr k]
  exact p.vacancy_iso (p.eval.map_isIso (tBraid _ _).hom_isIso)
    (p.eval.map_isIso (tBraid _ _).hom_isIso) (p.eye.active.wl_braid _ _)

end Lamp

theorem vacancy_scale {A B C Y D E : Tokens}
    (c : CatWords A B C) (d : CatWords B Y D)
    (e : CatWords C Y E) (e' : CatWords A D E)
    (i : I) (g : EntryCoin M i Y)
    (p : Lamp (M.bench i)) (k : p.Good)
    (x : ((M.book i).mul A B C).IsIso)
    (y : ((M.book i).mul A D E).IsIso) :
    let f := p.eye.map (put M i B Y D g)
    let h := p.eye.map (put M i C Y E g)
    let r := (M.bench i).rank (M.V i A)
    p.ν h.ker.obj = p.ν f.ker.obj * r ∧
    p.ν h.range.quot = p.ν f.range.quot * r := by
  have z := congrArg p.eye.map (spectator_put c d e e' i g)
  rw [Bench.Eye.map_seq, Bench.Eye.map_seq, Bench.Eye.map_passive,
    Bench.Eye.map_passive, Bench.Eye.map_wl] at z
  obtain ⟨a, b⟩ := p.vacancy_iso (p.eval.map_isIso x) (p.eval.map_isIso y) z.symm
  dsimp only
  rw [← a, ← b]
  exact p.vacancy_wl k ..

open Filter Slots
open scoped Topology

variable {p : Lamps M} {s : Station I}
variable {S T : Finset ℕ}

namespace Slots
variable {F : Face} {A : Tokens} {m : Marker} {R δ : ℝ} {K : Kit}

theorem test (z : TestWord F K R A m) (S) :
    TestWord (F.onSlots S) K R (A.onSlots S) (m.onSlots S) where
  valid := (subset _ _).trans z.valid
  fits := fits z.fits _
  supp := by rw [width]; exact supports z.supp _
  nonneg c := by
    rw [width, Qty.onSlots]
    split; exact z.nonneg _
    exact le_rfl
  bound c := by
    rw [Tokens.widthR, width, Qty.onSlots]
    split; exact z.bound _
    exact (Rat.cast_le (K := ℝ)).mpr (z.nonneg c) |>.trans (z.bound c)
  marked := mark z.marked _
  slots := by
    change m.slots ∩ S = _
    rw [Face.slots_onSlots, z.slots]

theorem margin (z : Margin F δ A) (S) :
    Margin (F.onSlots S) δ (A.onSlots S) := by
  intro s hs
  rw [Face.slots_onSlots, Finset.mem_inter] at hs
  obtain ⟨k, hk, h⟩ := z s hs.1
  refine ⟨k, Finset.mem_filter.mpr ⟨hk, hs.2⟩, ?_⟩
  rw [Tokens.widthR, width, Qty.onSlots, ite_eq_left hs.2]
  exact h

end Slots

namespace Vacant
variable {Y : I → Tokens} {g : Coins M Y}

theorem knobs {t : Station I} (z : Vacant s p g) (u : s.U = t.U)
    (f : s.F = t.F) (k : s.K = t.K) (c : s.s = t.s) :
    Vacant t p g := by
  cases s; cases t
  dsimp only at u f k c
  subst_vars
  intro A m R δ hδ test fit
  exact z A m R δ hδ test ⟨fit.disj, fit.before⟩

/-- Small families through product normalization. -/
private theorem small_via (m : I → Marker)
    {X Z : ∀ i, (p i).C} (r : I → ℝ) (k : ℝ)
    (bound : ∀ᶠ i in s.U.f, r i ≤ k * (s.onSlots T).unit (markers m T) i)
    (unit : ∀ᶠ i in s.U.f, s.unit m i =
      (s.onSlots S).unit (markers m S) i * (s.onSlots T).unit (markers m T) i)
    (q : Small (s.onSlots S) p (markers m S) X)
    (scale : ∀ᶠ i in s.U.f, (p i).ν (Z i) = (p i).ν (X i) * r i) :
    Small s p m Z := by
  have h := Tendsto.mul_const k q
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun i => div_nonneg ((p i).ν_nonneg _) (Scale.unit_pos ..).le) ?_
  filter_upwards [bound, unit, scale] with i bi ui si
  rw [si, ui, ← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (Scale.unit_pos ..)).mpr bi)
    (div_nonneg ((p i).ν_nonneg _) (Scale.unit_pos ..).le)

private abbrev inserted (p : Lamps M) (g : Coins M Y) (i) (A) :=
  (p i).eye.map (put M i A (Y i) (A ∪ Y i) (g i))

private theorem scale
    (b : Bisects s S T) {i} (g : Coins M Y)
    (iso : Opens M s S T i)
    (gd : (p i).Good)
    (vy : Y i ⊆ (s.K i).tokens) (fy : (Y i).Fits (s.F.onSlots S))
    {A : Tokens} (va : A ⊆ (s.K i).tokens) (fa : A.Fits s.F)
    (d : Disjoint A (Y i)) :
    let r := (M.bench i).rank (M.V i (A.onSlots T))
    let h := inserted p g i A
    let h' := inserted p g i (A.onSlots S)
    (p i).ν h.ker.obj = (p i).ν h'.ker.obj * r ∧
      (p i).ν h.range.quot = (p i).ν h'.range.quot * r := by
  have l : (Y i).onSlots S = Y i := by
    refine Finset.filter_true_of_mem fun t ht => ?_
    have := fy.1 t ht
    rw [Face.slots_onSlots] at this
    exact (Finset.mem_inter.mp this).2
  have f := fa.union (fy.enlarge (Face.onSlots_subset ..))
  have v := Finset.union_subset va vy
  have right : (A ∪ Y i).onSlots T = A.onSlots T := by
    rw [Slots.union, Slots.empty l b.disjoint, Finset.union_empty]
  have left : (A ∪ Y i).onSlots S = A.onSlots S ∪ Y i := by rw [Slots.union, l]
  have cat (B : Tokens) (z : B.Fits s.F) :
      CatWords (B.onSlots T) (B.onSlots S) B :=
    ⟨Slots.disjoint _ b.disjoint.symm, b.symm.union z⟩
  have ce := cat _ f
  have ie := iso.symm _ v f
  rw [left, right] at ce ie
  exact vacancy_scale (cat A fa) ⟨d.mono_left (Slots.subset ..), rfl⟩
    ⟨d, rfl⟩ ce i (g i) _ gd (iso.symm _ va fa) ie

/-- Lift vacancy from one wing; the spectator station only needs positivity.
Width control on the insertion isn't required. -/
theorem lift (z : Vacant (s.onSlots S) p g) (b : Bisects s S T)
    (y : Allowed s.U s.K (s.F.onSlots S) Y)
    (good : ∀ᶠ i in s.U.f, (p i).Good)
    (iso : ∀ᶠ i in s.U.f, Opens M s S T i)
    (pos : ∃ vol, Positive s.U s.K (s.F.onSlots T) s.s M.book
      (fun i => (p i).cost) vol) :
    Vacant s p g := by
  intro A m R δ hδ test fit
  have left := z (words A S) (markers m S) R δ hδ
    (test.mono fun _ h => ⟨Slots.test h.1 S, Slots.margin h.2 S⟩) (fit.onSlots S)
  have unit : ∀ᶠ i in s.U.f, s.unit m i =
      (s.onSlots S).unit (markers m S) i * (s.onSlots T).unit (markers m T) i := by
    filter_upwards [test] with i h
    simp only [Station.unit, Station.onSlots, Scale.unit, markers, Marker.word_onSlots]
    rw [← Finset.prod_union (Slots.disjoint _ b.disjoint),
      b.union (h.1.fits.mono h.1.marked.subset)]
  obtain ⟨_, pos⟩ := pos
  obtain ⟨k, _, hc⟩ := pos.rank_bound R
  let r i := (M.bench i).rank (M.V i (words A T i))
  have bd : ∀ᶠ i in s.U.f, r i ≤ k * (s.onSlots T).unit (markers m T) i :=
    (test.and hc).mono fun _ h => h.2 _ _ (Slots.test h.1.1 T)
  refine ⟨small_via m r k bd unit left.1 ?_, small_via m r k bd unit left.2 ?_⟩
  · filter_upwards [iso, good, y.valid, y.fits, test, fit.disj] with i o p v f t d
      using (scale b g o p v f t.1.valid t.1.fits d).1
  · filter_upwards [iso, good, y.valid, y.fits, test, fit.disj] with i o p v f t d
      using (scale b g o p v f t.1.valid t.1.fits d).2

end Vacant

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
