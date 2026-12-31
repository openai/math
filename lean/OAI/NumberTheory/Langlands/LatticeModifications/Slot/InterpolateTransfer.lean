module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.SlideAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Coast
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Slot transfer from canvas comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open scoped Ac
open Filter BLine Cyc
open FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
open Scope.Quake
local notation "o" => Cyc.base p 0
variable {a : S.QuakeShape}
  {T δ D : ℝ} {target : Set (Cyc.K p)}
  {H : Chamber (base p 0) target T δ D}
variable {L : Lot S} {n : ℕ} {t : ℤ → S.clock.Panel → StringTag p} {dc : ℝ}
  (e : Engine a t dc)
variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]
  [LocalCore C] [SemTensor C] [TailTensor C]

variable {d : Diary p C} {V : Vox R p C} {fee : ℝ}

private lemma below {X : FB C} (g : Glass d X) {z : Cyc.K p} {t : ℝ} (ht : 0 < t)
    {W : Sb (win t X)} {x b : ℝ}
    (h : |x - g.cost z t W| ≤ t * (b * g.amp)) :
    x ≤ (len (FG C) (gen C g.Z) + b*g.amp) * t := by
  have hc : g.cost z t W ≤ t * len (FG C) (gen C g.Z) := by
    have ht' := rk_genRed t (⊤ : Sb (gen C g.Z))
    rw [genRed_top, max_eq_left ht.le, Sb.rk_top (gen C _)] at ht'
    rw [← ht']
    exact rk_mono le_top
  linarith only [hc, (abs_le.mp h).2]

include e
/-- Raw-specific solo and rehearsal machinery imply unary. -/
lemma Solo.unary (h : Solo d V l a L n fee) (slide : SlideAPI p C)
    (law : DeformLaw) {y} (hy : Matin d y) :
    Unary V l a t L y dc (2 * fee) n := by
  intro P hp ε he
  have hε := half_pos he
  obtain ⟨T,⟨s, near⟩, ht⟩ := (((slide y hy _ hε).and
    ((tendsto_gap_genRed (L.cut V P) (y 0)).eventually
      (le_mem_nhds (sub_lt_self _ hε)))).and (eventually_gt_atTop 0)).exists
  let resp (j : ℤ) (u : ℝ) (W : Sb (win u (L.wire V))) :=
    ∃ Q : Pose (a.play l (t j)), W = genRed u (L.cut V Q) ∧
      L.Has n Q ∧ P.Mark Q ∧ Grip dc P.pair Q.pair
  have lift : ∀ g : Glass d (L.wire V), Lift g (genRed T (L.cut V P)) resp fee := by
    intro g
    obtain ⟨k, hk, power⟩ := h g
    filter_upwards [eventually_land e l ht hk] with D land
    refine ⟨len (FG C) (gen C g.Z) + fee*g.amp, fun target δ H => ?_⟩
    obtain ⟨c,hc,cg⟩ := extendSolo e (H := H) law hp
    obtain ⟨f,hf,bds⟩ := power H c
    refine ⟨f,hf,?_,fun z hz => ⟨below g (H.width_pos _ hz)
      (bds ⟨z,hz⟩ _ (Pose.Seen.refl ..)), ?_⟩⟩
    · have hb := bds H.origin P (hc.center _)
      rw [show H.origin.val = o from rfl] at hb
      rw [H.center] at hb
      linarith only [(abs_le.mp hb).1]
    · intro j tall deep touch
      have hl := land H ⟨z,hz⟩ j tall deep touch
      obtain ⟨Q,hs,hg,hq,mark⟩ := hl.exists_seen hc
      exact ⟨_, ⟨Q, rfl, hq, mark, ((cg _).mono hl.deep).trans hg⟩,
        sub_le_iff_le_add'.mp (abs_le.mp (bds _ Q hs)).2⟩
  filter_upwards [s _ _ _ lift] with j hj
  obtain ⟨u,hu,W,⟨Q,rfl,hq,m,grip⟩,high⟩ := hj
  have ub : gap (genRed u (L.cut V Q)) (genRed u (y j)) / u ≤ gap (L.cut V Q) (y j) := by
    apply (div_le_iff₀' (ht.trans_le hu)).mpr
    simpa only [genRedMono_scale, max_eq_left (ht.trans_le hu).le] using!
      (genRedMono u _).gap_le (L.cut V Q) (y j)
  exact ⟨Q,hq,m,grip, by linarith only [ub, near, high]⟩

lemma Duet.binary {M : Lot S} (h : Duet d V l a L M n fee) (slide : SlideAPI p C)
    (law : DeformLaw) (ord : a.Ordinary) {y} (hy : Matin d y) :
    Binary V l a t L M y dc (2 * fee) n := by
  intro ε he
  filter_upwards [slide y hy _ he, eventually_gt_atTop 0] with T s ht
  intro dl dr B N m P Q hp hq
  let resp (j : ℤ) (u : ℝ) (W : Sb (win u (L.wire V ⊗ₒ M.wire V))) :=
    ∃ (B' : (a.play l (t j)).Pair)
      (P' : Fin N → Pose (a.play l (t j)))
      (Q' : Fin m → Pose (a.play l (t j))),
      W = (L.sum V u P').tensor (M.sum V u Q') ∧
      Grip dc B B' ∧
      L.Staged n u dl.g B' P' ∧ M.Staged n u dr.g B' Q' ∧
      (∀ i, (P i).Mark (P' i)) ∧ (∀ i, (Q i).Mark (Q' i))
  have lift (g : Glass d _) :
      Lift g ((L.sum V T P).tensor (M.sum V T Q)) resp (N * m * fee) := by
    obtain ⟨k,hk,power⟩ := h N m g
    obtain ⟨K,hk',gl,gr⟩ : ∃ K, k ≤ K ∧ (∀ i, dl.g i ≤ K) ∧ (∀ i, dr.g i ≤ K) :=
      ((eventually_ge_atTop k).and ((eventually_all.mpr fun i =>
        eventually_ge_atTop (dl.g i)).and (eventually_all.mpr fun i =>
        eventually_ge_atTop (dr.g i)))).exists
    filter_upwards [eventually_land e l ht (hk.trans_le hk')] with D land
    refine ⟨len (FG C) (gen C g.Z) + N*m*fee*g.amp, fun target δ H => ?_⟩
    obtain ⟨b,hb,st⟩ := extendStage e (H := H) law ord B
    obtain ⟨c,hc,pc⟩ := st dl hp
    obtain ⟨d,hd,pd⟩ := st dr hq
    obtain ⟨f,hf,bds⟩ := power H c d
    refine ⟨f,hf,?_,fun z hz => ⟨below g (H.width_pos _ hz)
      (bds ⟨z,hz⟩ _ _ (fun _ => Pose.Seen.refl ..) (fun _ => Pose.Seen.refl ..)), ?_⟩⟩
    · have ctr := bds H.origin P Q (fun i => (hc i).center _) (fun i => (hd i).center _)
      rw [show H.origin.val = o from rfl, H.center] at ctr
      linarith only [(abs_le.mp ctr).1]
    · intro j tall deep touch
      have hl := land H ⟨z,hz⟩ j tall deep touch
      obtain ⟨b',grip,big⟩ := hl.land (b ⟨z,hz⟩)
      obtain ⟨P',cp,p',mp⟩ := hl.stage hc hk' gl big (pc _)
      obtain ⟨Q',cq,q',mq⟩ := hl.stage hd hk' gr big (pd _)
      exact ⟨_,⟨b', P', Q', rfl, ((hb _).mono hl.deep).trans grip, p',q',mp,mq⟩,
        sub_le_iff_le_add'.mp (abs_le.mp (bds _ P' Q' cp cq)).2⟩
  filter_upwards [s _ _ _ lift] with j hj
  obtain ⟨u,hu,W,⟨B',P',Q',rfl,grip,p',q',mp,mq⟩,high⟩ := hj
  exact ⟨u,hu,B',P',Q',grip,p',q',mp,mq,
    by rw [mul_left_comm _ 2 fee]; exact high⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
