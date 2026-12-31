module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.FullTestCubes
import OAI.NumberTheory.Langlands.LatticeModifications.Test.ShortCube
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inlet
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.EffTri

/-!
# Scalar prescription
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Cube Filter DG
open scoped Ac Topology

/-- A diagonal auxiliary action. Includes scalar action as a special case. -/
structure Sheen (M : Machine I) (p : Batch M.N) where
  f : ∀ (i : I) (j : (p i).idx), (M.bench i).Arr ((p i).term j).aux ((p i).term j).aux

namespace Sheen

variable {p : Batch M.N}

def mx (a : Sheen M p) : MX M p p :=
  fun i _ => Mat.rows (fun j => j) (fun j => Ent.ofEq _ _ rfl (a.f i j))

def Shiny (S : Stock M) (a : Sheen M p) : Prop :=
  ∃ b, Tendsto b S.U.f (𝓝 (1 : ℝ)) ∧
    ∀ᶠ i in S.U.f, ∀ j,
      (M.bench i).s.Supports (S.w.region i) (a.f i j) ∧
      b i * (M.bench i).rank ((p i).term j).aux ≤ (S.v.lamp i).eye.cost (a.f i j)

lemma uses {a : Sheen M p} (h : Shiny S a) : MX.Uses S.U S.w.region a.mx := by
  filter_upwards [h.choose_spec.2] with i k j x y
  unfold mx MX.val
  rcases eq_or_ne x y with rfl|e
  · rw [Mat.rows_same]
    exact Shuttle.supports_ofEq _ _ _ (k x).1
  · rw [Mat.rows_ne _ _ e,Car.arr_zero]
    exact Stored.supports_zero ..

def prefixing (a : Sheen M p) (q : Batch M.N) : Sheen M (fun i => (q i).mul (p i)) :=
  ⟨fun i j => (M.bench i).A.wl ((q i).term j.1).aux (a.f _ j.2)⟩

lemma prefixing_mx (a : Sheen M p) (q) :
    (a.prefixing q).mx = a.mx.wl q := by
  refine MX.ext fun i j => Mat.ext fun ⟨k,x⟩ ⟨l,y⟩ => ?_
  unfold mx MX.wl MX.val
  rcases eq_or_ne k l with rfl|e
  · rw [Mat.wl_same]
    rcases eq_or_ne x y with rfl|d
    · rw [Mat.rows_same,Mat.rows_same,Ent.wl_ofEq]
      rfl
    · rw [Mat.rows_ne _ _ (fun e => d (congrArg Prod.snd e)), Mat.rows_ne _ _ d]
      exact (map_zero (AddMonoidHom.mk' (Ent.wl _) (fun f g => Ent.wl_add f g _))).symm
  · rw [Mat.wl_ne _ _ _ _ e,Mat.rows_ne _ _ (fun d => e (congrArg Prod.fst d))]

lemma Shiny.prefixing {a : Sheen M p} (h : Shiny S a) (q) : Shiny S (a.prefixing q) := by
  obtain ⟨b,t,k⟩ := h
  refine ⟨b,t,?_⟩
  filter_upwards [k] with i hi j
  unfold Sheen.prefixing
  refine ⟨(hi j.2).1.wl _,?_⟩
  change b i * (M.bench i).rank (_ ⊗ₒ _) ≤ (S.v.lamp i).eye.cost ((M.bench i).A.wl _ _)
  rw [Bench.Eye.cost_wl,Bench.rank_tensor,mul_comm ((M.bench i).rank _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hi j.2).2 (Bench.rank_nonneg ..)

private lemma diag {C : Ac} [Abel C] [Measured C] {ι : Type} [Fintype ι] {X : ι → C}
    (P : BiproData X) (f : Mor P.obj P.obj) (g : ∀ i, Mor (X i) (X i))
    (h : ∀ i, P.incl i ≫ₐ f = g i ≫ₐ P.incl i)
    {b : ℝ} (k : ∀ i, b * len C (X i) ≤ (len C).rk (g i)) :
    b * len C P.obj ≤ (len C).rk f := by
  have eq : f ≫ₐ P.iso.hom = P.iso.hom ≫ₐ bipro.map g := by
    refine P.ext_out fun i => ?_
    rw [← Mor.seq_assoc,h,← Mor.seq_assoc (P.incl i)]
    simp
  rw [← Length.rk_seq_monic _ _ P.iso.hom_isIso.monic, eq,
    Length.rk_epic_seq _ P.iso.hom_isIso.epic, Length.rk_bipro_map,
    Length.iso _ P.iso, Length.apply_bipro, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => k i

private lemma fired {a : Sheen M p} (v : Viewer M) (i : I)
    {b : ℝ} (h : ∀ j, b * (M.bench i).rank ((p i).term j).aux ≤
      (v.lamp i).eye.cost (a.f i j)) :
    b * len _ (v.obj p i) ≤ (len _).rk (v.map a.mx i) := by
  let e := (v.lamp i).eye
  let g (j) := (M.bench i).A.wr (a.f i j) ((M.R i).v ((p i).term j).g)
  apply diag (e.eval.mapBipro (M.wireBipro i (p i))) (v.map a.mx i)
      (fun j => e.map (g j))
  · intro j
    change e.map ((M.bench i).F.map (M.into i (p i) j)) ≫ₐ
      e.map (M.fire i (Mat.rows _ _)) =
        _ ≫ₐ e.map ((M.bench i).F.map (M.into i (p i) j))
    rw [← Bench.Eye.map_seq, M.into_fire_rows,
      Ent.eval,Ent.ofEq,Car.act_regrade,Car.act_pure,Bench.Eye.map_seq]
  · intro j
    change b * len _ (e.eval (_ ⊗ₒ _)) ≤ _
    rw [e.len_eval,mul_left_comm,← le_div_iff₀' e.scale_pos,Bench.rank_tensor]
    change _ ≤ e.cost ((M.bench i).A.wr _ _)
    rw [← mul_assoc,Bench.Eye.cost_wr]
    exact mul_le_mul_of_nonneg_right (h j) (Bench.rank_nonneg ..)

variable [Serre.Available.{0}]

private lemma iso_total {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    {U : UFrame I} {X : ∀ i, C i} (ok : (U.ranked C).ok X)
    (f : ∀ i, Mor (X i) (X i)) {b} (t : Tendsto b U.f (𝓝 (1 : ℝ)))
    (h : ∀ᶠ i in U.f, b i * len _ (X i) ≤ (len _).rk (f i)) :
    ((U.ranked _).totalMap _ _ f).IsIso := by
  rw [ULPlan.totalMap,dite_eq_left ⟨ok,ok⟩]
  refine (IsoA.hom_isIso _).seq (Mor.IsIso.seq ?_ (IsoA.inv_isIso _))
  rw [(len_faithful _).isIso_iff,and_self]
  refine le_antisymm (Length.rk_le_src ..) ?_
  let x := (U.ranked _).obj X ok
  have r := le_of_tendsto_of_tendsto (t.mul (U.ranked_transfers C x))
    ((U.ranked_transfers C).rk x x f) h
  rwa [one_mul] at r

lemma Shiny.see {q} {a : Sheen M q.box}
    (h : Shiny S a) (k : S.Fit q) :
    IsIso (S.see q q a.mx) := by
  obtain ⟨_,t,e⟩ := h
  obtain ⟨i,l,r⟩ := iso_total k (S.v.map a.mx) t (e.mono fun _ d =>
    fired _ _ (fun j => (d j).2))
  exact ⟨⟨i,l,r⟩⟩

end Sheen

variable [Serre.Available.{0}]

omit [Serre.Available] in
private lemma goodTot {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    (X : Vtx 1 ⥤ C) (h : ∀ {v w} (f : v ⟶ w), IsIso (X.map f)) :
    cpx.Acyclic (tot X) := by
  have u : IsIso (Functor.whiskerRight (link 0) X) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => h _)
  obtain ⟨_,t⟩ := Cube.tri 0 X
  change (cpx C).triCat.tri _ _ at t
  exact cpx.thick_acyclic.toStable.via_zero (t.iso₁_iff.mp (by infer_instance))

def blink {p : S.Packet} (f : p ⟶ p) : Vtx 1 ⥤ S.Packet where
  obj _ := p
  map {v w} _ := if v 0 = w 0 then 𝟙 p else f
  map_id _ := ite_eq_left rfl
  map_comp {x y z} a b := by
    have h₁ := le a 0
    have h₂ := le b 0
    generalize x 0 = i at *
    generalize y 0 = j at *
    generalize z 0 = k at *
    cases i <;> cases j <;> cases k <;> simp_all [show ¬ true ≤ false from by decide]

variable {p : S.Packet} {a : Sheen M p.val.box}

theorem Sheen.positive (h : Shiny S a) (br : S.Bright) :
    S.Positive (blink (S.book.arrow p p a.mx)) := by
  intro m u D r k t g d
  apply goodTot
  intro v w f
  change IsIso (S.arrow u (if v 0 = w 0 then 𝟙 p else _))
  split
  · rw [k.id p (d v)]
    infer_instance
  rw [arrow_of (go le_rfl (uses h)),← prefixing_mx]
  exact (h.prefixing u.box).see (br (g v))

omit [Serre.Available] in
private lemma blink_map (f : p ⟶ p) :
    (blink f).map (Cube.hom (bot_le (a := ⊤))) = f := rfl

theorem Sheen.unit [RoofLaw] (h : Shiny S a) (d : S.Detects) :
    IsIso (S.test.gen.map (S.book.arrow p p a.mx)) := by
  have z := Positive.null (positive h d.bright) d
  rw [← blink_map (S.book.arrow p p a.mx)]
  exact S.test.unit_of_null_cube _ z (Cube.hom (bot_le (a := ⊤)))

omit [Serre.Available]

/-- Endomorphisms of the unit (scalar inclusion on any spectator). -/
abbrev Scalar (M : Machine I) := ∀ i, (M.bench i).Arr (tUnit _) (tUnit _)

def scalarSheen (f : Scalar M) (p) : Sheen M p :=
  ⟨fun i j =>
    (M.bench i).F.map (tLUnit _).inv ≫ₐ
      (M.bench i).A.wr (f i) ((p i).term j).aux ≫ₐ
      (M.bench i).F.map (tLUnit _).hom⟩

theorem shiny_scalar (f : Scalar M)
    (h : ∀ᶠ i in S.U.f, (M.bench i).s.Supports (S.w.region i) (f i))
    (t : Tendsto (fun i => (S.v.lamp i).eye.cost (f i)) S.U.f (𝓝 1))
    (p) :
    Sheen.Shiny S (scalarSheen f p) := by
  refine ⟨_,t,?_⟩
  filter_upwards [h] with i k j
  unfold scalarSheen
  let s := (M.bench i).s
  refine ⟨(s.supports_passive _ _).seq ((k.wr _).seq (s.supports_passive _ _)),?_⟩
  dsimp only
  rw [Bench.Eye.cost_iso_seq, Bench.Eye.cost_seq_iso,Bench.Eye.cost_wr]
  · exact AF.map_isIso _ (IsoA.hom_isIso _)
  · exact AF.map_isIso _ (IsoA.inv_isIso _)

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
