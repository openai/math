module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.FocusJudge
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.MassBasic

/-!
# The fog scope theorem
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen

open CategoryTheory.Langlands

open _root_.CategoryTheory

variable {s : Format} {D : TriCat.{0}} {E : Ac.{0}} {R : Screen s D E} {X Y : D}

public lemma Up.of_iso {n} (h : R.Up n X) (i : X ≅ Y) : R.Up n Y :=
  fun l j hj => (h l j hj).of_iso (obsIso _ i.symm _)

variable [Abel E]

public lemma Tests.of_iso (h : R.Tests X) (i : X ≅ Y) : R.Tests Y := by
  let e : IsoA (D.pack X) (D.pack Y) := ⟨D.packMor i.hom,D.packMor i.inv,
    i.hom_inv_id,i.inv_hom_id⟩
  exact fun t => (ExactChain.iso_iff (fun _ => (R.view _).iso e)
    (fun k => ((R.edge t k).natural e.hom).symm)).mp (h t)

public lemma Ready.of_iso (h : R.Ready X) (i : X ≅ Y) : R.Ready Y :=
  ⟨h.1.of_iso i, h.2.of_iso i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Gauge DG _root_.CategoryTheory Limits Filter
open scoped Ac

variable {s : Format} {I : Type} {g : Gauge I}
  {C : I → DGCat.{0}} [∀ i, Stable (C i)] {P : BUP.Prices C}
  {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]
  [Serre.Available.{0}]

variable {R : ∀ i, Screen s (C i).triCat (E i)} [BUP.Law]

namespace Scope

variable (S : Scope g P R) (p : ∀ i, (R i).Projects (P i))
include p

omit [BUP.Law] [Serre.Available] in
public lemma window (X : g.Air P) :
    ∃ B : Finset ℤ, 0 ∈ B ∧ ∀ᶠ i in g.f, ∀ l j, j ∉ B →
      IsZeroA (obs ((R i).view l) (X.1 i) j) := by
  obtain ⟨a,b,x⟩ := X.band
  let d := (s.depth : ℝ)+1/100
  refine ⟨insert 0 (Finset.Icc ⌊-b-d⌋ ⌈d-a⌉), by simp, ?_⟩
  filter_upwards [x] with i h l j hj
  by_cases v : -(j : ℝ) < a - d
  · exact ((p i).forward l).above ((P i).high_ge h.1) j v
  apply ((p i).forward l).below h.2
  change b+d < _
  by_contra! e
  exact hj (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr
    ⟨(Int.cast_le (R := ℝ)).mp ((Int.floor_le _).trans (by linarith)),
        (Int.cast_le (R := ℝ)).mp (le_trans (by linarith) (Int.le_ceil _))⟩))

public lemma total_pos (X : g.Air P) (v : S.screen.Pos X.z) (l) :
    g.bar (fun i => total ((R i).view l) (X.1 i)) =
      g.cost E ((S.screen.view l).sample X.z) := by
  obtain ⟨B,b,w⟩ := window p X
  rw [← obs_zero, (S.compare l).cost_obs]
  have e := g.congr (w.mono fun i h =>
    show total ((R i).view l) (X.1 i) = ∑ j ∈ B, len _ (obs ((R i).view l) (X.1 i) j)
    from finsum_eq_sum_of_support_subset _ (fun j hj => by_contra fun k =>
      hj ((len _).isZero (h l j k))))
  rw [e,bar_sum,Finset.sum_eq_single_of_mem _ b]
  exact fun _ _ hj => (S.pos_iff X).mp v l _ hj

lemma mass {Y : g.world P} (v : S.screen.Pos Y) :
    g.mass P Y ≤ (1/250) * g.cost E ((S.screen.view s.box).sample Y) := by
  obtain ⟨X,⟨e⟩⟩ := (g.clear P).valid.exists_rep Y
  rw [Gauge.mass,(g.clear P).mass _ e, ← (g.cost E).iso ((S.screen.view s.box).sampleIso e),
    ← S.total_pos p X (v.of_iso e.symm)]
  refine (g.le fun i => (p i).cost_total _).trans_eq ?_
  rw [bar_mul]
  congr 1

lemma sees (c : S.screen.Cohom) : S.screen.Sees where
  cohom := c
  detect {Y} h := by
    obtain ⟨X,⟨i⟩⟩ := (g.clear P).valid.exists_rep Y
    apply ((g.clear P).isZero Y).mpr
    apply le_antisymm
    · have t := h s.box 0
      rw [obs_zero] at t
      exact (S.mass p h.pos).trans_eq (by rw [(g.cost E).isZero t,mul_zero])
    · rw [Gauge.mass,(g.clear P).mass X i]
      exact g.nonneg fun i => (P i).mass_nonneg _
  tests {Y} v := by
    obtain ⟨X,⟨i⟩⟩ := (g.clear P).valid.exists_rep Y
    exact (FocusPass.judge_tests S X p (v.of_iso i.symm)).of_iso i
  splits {Y} v := by
    obtain ⟨X,⟨i⟩⟩ := (g.clear P).valid.exists_rep Y
    exact ⟨_,_,(Air.cut X (1/2)).of_iso (.refl _) i (.refl _),FocusPass.judge_cut S X p _ _
      (by constructor <;> norm_num) (fun j => (P j).cut (1/2) _) (v.of_iso i.symm)⟩

variable (c : S.screen.Cohom)
include c

lemma top (X : g.Air P) (v : S.screen.Pos X.z) : IsZero (X.upper (1/8)).z := by
  have h := S.sees p c
  obtain ⟨a,b⟩ := FocusPass.judge_cut S X p (X.upper (1/8)) (X.lower (1/8))
    (by constructor <;> norm_num) (fun i => (P i).cut (1/8) _) (h.ready v)
  exact (h.tight (X.cut _) a b).1 v.down

lemma bot (X : g.Air P) (v : S.screen.Pos X.z) : IsZero (X.lower (-1/8)).z := by
  have h := S.sees p c
  have up : S.screen.Up 1 (X.shift 1).z :=
    (v.up.shift 1).of_iso (X.shift_iso 1).some.symm
  let a : ℝ := -1/8+1
  obtain ⟨u,d⟩ := FocusPass.judge_cut S (X.shift 1) p ((X.shift 1).upper a) ((X.shift 1).lower a)
    (by constructor <;> norm_num [a]) (fun i => (P i).cut a _) up.ready
  have z := (h.tight ((X.shift 1).cut _) u d).2 up
  exact ((X.lower (-1/8)).susp ((X.shift 1).lower a) (fun i =>
    (P i).lower_susp ((C i).triCat.shift_one _) _)).isZero_iff.mp z

lemma sound : S.Sound where
  sees := S.sees p c
  narrow {Y} v := by
    obtain ⟨X,⟨i⟩⟩ := (g.clear P).valid.exists_rep Y
    let L := Air.lower X (1/8)
    have z := S.top p c X (v.of_iso i.symm)
    let j : L.z ≅ Y := ((Air.cut X _).iso₂ z).some.symm ≪≫ i
    let U := L.upper (-1/8)
    have hz := S.bot p c L (v.of_iso j.symm)
    exact ⟨U, ⟨((L.cut _).iso₁ hz).some ≪≫ j⟩, .of_forall fun k =>
      ⟨(P k).upper_high _ _, ((P k).cut _ _).low_A ((P k).lower_low _ _)⟩⟩
  tails X v :=
    ⟨(Air.upper X _).isZero.mp (S.top p c X v),(Air.lower X _).isZero.mp (S.bot p c X v)⟩
  mass := S.mass p
  cut H X L := FocusPass.judge_cut S X p H L

end Scope

public theorem scopeAPI : ScopeAPI where
  clear g _ _ P := g.clear P
  scope g _ _ P _ _ _ R p := by
    obtain ⟨S,c⟩ := Scope.exists_scope (g := g) (P := P)
      (fun i => (p i).cohom) (fun i l => ((p i).forward l).cost)
    exact ⟨S,S.sound p c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
