module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Rectangle
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.StringDiagramTactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Filling on the right

Take a cut K in X. A map out of X⊗D gives, by putting columns into
the second slot, many maps out of X. If K stays nearly killed by
all these maps, a slightly smaller cut travels: even its full
cylinder with D has small image (regardless of the rank of D).

This is an inexact rectangle lemma. We use the approximate
tangent-space argument: the travelling cut works with arbitrarily
small error *mod a common error cut*, and then even when summing
over a basis of D this works. To speak of a basis while avoiding
interference, we use fresh coordinate choices.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Rectangle

open scoped Ac
variable {B : Bench} {H : Heart} {e : B.Eye H} {X D : B.N}

@[expose] public def tap (e : B.Eye H) (X : B.N)
    (c : Mor (e.eval (tUnit B.N)) (e.eval D)) :
    Mor (e.eval X) (e.eval (X ⊗ₒ D)) :=
  e.eval.map (tRUnit X).inv ≫ₐ e.active.wl X c

lemma wl_sum {ι : Type} [Fintype ι] (f : ι → Mor (e.eval D) (e.eval D)) :
    e.active.wl X (∑ i, f i) = ∑ i, e.active.wl X (f i) :=
  let q := AddMonoidHom.mk' (@Active.wl _ _ _ _ e.active _ _ X) (e.active.wl_add X)
  map_sum q f _

lemma split (e : B.Eye H) {n : ℕ} (hn : B.rank D ≤ n)
    (g : Mor (e.eval X) (e.eval X)) :
    ∃ (p : Fin n → Mor (e.eval (X ⊗ₒ D)) (e.eval X))
      (c : Fin n → Mor (e.eval (tUnit B.N)) (e.eval D)),
      ∑ i, p i ≫ₐ tap e X (c i) = aid _ ∧
      ∀ i, e.active.wr g D ≫ₐ p i = p i ≫ₐ g := by
  let U : Fin n → B.N := fun _ => tUnit B.N
  obtain ⟨E,hE⟩ := B.has_rank _ (sub_nonneg.mpr hn)
  have rank : B.rank (bip D E) = B.rank (bipro U) := by
    rw [B.rank_bip, hE, add_sub_cancel ..]
    apply mul_left_cancel₀ e.scale_pos.ne'
    rw [← e.len_eval, (len _).iso (e.eval.biproIso U), (len _).apply_bipro]
    simp [U, e.len_view, mul_comm]
  obtain ⟨r,hr,hg⟩ := e.store.exists_tiny g
  have hb := B.S.bank_top.sdiff hr
  obtain ⟨u,hu⟩ := e.store.exists_iso (X := bip D E) (Y := bipro U) hb
    (e.view.iso (B.iso rank).some)
  let a := e.eval.map bip.inl ≫ₐ u.hom
  let b := u.inv ≫ₐ e.eval.map bip.fst
  have ab : a ≫ₐ b = aid _ := by simp [a,b,← AF.map_seq]
  let v i := a ≫ₐ e.eval.map (bipro.proj U i)
  let c i := e.eval.map (bipro.incl U i) ≫ₐ b
  have id : ∑ i, v i ≫ₐ c i = aid _ := by
    simp only [v,c,Mor.seq_assoc]
    rw [← Mor.seq_sum]
    simp only [← Mor.seq_assoc _ _ b, ← Mor.sum_seq, ← e.eval.map_seq, ← e.eval.map_sum]
    rw [bipro.total, e.eval.map_aid, Mor.seq_aid, ab]
  refine ⟨fun i => e.active.wl X (v i) ≫ₐ e.eval.map (tRUnit X).hom, c, ?_, ?_⟩
  · have eq i :
        (e.active.wl X (v i) ≫ₐ e.eval.map (tRUnit X).hom) ≫ₐ tap e X (c i) =
          e.active.wl X (v i ≫ₐ c i) := by
      rw [tap, Mor.seq_assoc, ← Mor.seq_assoc (e.eval.map _) _ _, ← AF.map_seq]
      simp [Active.wl_seq]
    simp_rw [eq]
    rw [← wl_sum, id, Active.wl_aid]
  intro i
  have vi : e.store.Supports (⊤ \ r) (v i) :=
    ((e.store.supports_passive _ _).seq hu).seq (e.store.supports_passive _ _)
  rw [← Mor.seq_assoc]
  have comm := hg.commute vi (by simp [disjoint_iff])
  unfold Active.Commute at comm
  rw [comm, Mor.seq_assoc, Active.wr_unit, Mor.seq_assoc]

lemma rk_sum_le {A T : H.C} {ι : Type} (s : Finset ι) (f : ι → Mor A T) :
    (len H.C).rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (len H.C).rk (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((len H.C).rk_add_le ..).trans (by gcongr)

/-- Clearing cylinders by testing all columns. -/
public theorem cylinder (w : e.Power) (rich : e.Rich)
    (K : Sb (e.eval X))
    {T : H.C} (h : Mor (e.eval (X ⊗ₒ D)) T)
    {r η : ℝ} (col : ∀ c, (len H.C).rk (K.incl ≫ₐ tap e X c ≫ₐ h) ≤ r)
    (pos : 0 < η) :
    ∃ L : Sb (e.eval X), L ≤ K ∧
      (len H.C).sb K - r ≤ (len H.C).sb L ∧
      (len H.C).rk ((w.cyl D L).incl ≫ₐ h) ≤ r + η := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B.rank D)
  have hp : 0 < (n:ℝ) := (B.rank_nonneg _).trans_lt hn
  obtain ⟨L,le,size,V,toll,col'⟩ := through K (fun c => tap e X c ≫ₐ h)
    (fun c d => ⟨c+d, by simp [tap,Active.wl_add, Mor.add_seq, Mor.seq_add]⟩)
    col (div_pos pos hp)
  obtain ⟨f,hf⟩ := rich.columns L L.incl
  let g := f ≫ₐ L.incl
  have hc : w.cyl D L = (e.active.wr g D).range := by
    have hr : L = g.push ⊤ := by rw [Mor.push_top]; exact (hf.trans L.range_incl).symm
    rw [hr, w.cyl_push, w.cyl_top, Mor.push_top]
  refine ⟨L,le,size,?_⟩
  rw [(len _).rk_incl_seq, hc, ← Mor.range_seq]
  change (len H.C).rk (e.active.wr g D ≫ₐ h) ≤ _
  obtain ⟨p,c,id,comm⟩ := split e hn.le g
  have net : (len H.C).rk ((e.active.wr g D ≫ₐ h) ≫ₐ V.proj) ≤ η := by
    rw [← Mor.seq_aid (e.active.wr g D), ← id, Mor.seq_sum, Mor.sum_seq, Mor.sum_seq]
    apply (rk_sum_le ..).trans
    have bound : (∑ _ : Fin n, η / n) = η := by simp [mul_div_cancel₀ _ hp.ne']
    apply le_trans _ bound.le
    apply Finset.sum_le_sum
    intro i _
    rw [← Mor.seq_assoc _ (p i), comm]
    simp only [g,Mor.seq_assoc]
    apply ((len H.C).rk_seq_le_right ..).trans
    apply ((len H.C).rk_seq_le_right ..).trans
    simpa only [Mor.seq_assoc] using col' (c i)
  have q := (len H.C).le_rk_seq_add (e.active.wr g D ≫ₐ h) V.proj
  rw [(len H.C).rk_proj] at q
  linarith only [q,net,toll,(len H.C).sb_add_quot V]

section coherence
-- When the available columns are tested as S → Y, we move a spectator
-- S across by using an aux D of reciprocal rank and a rebate d:S⊗D≅1.
variable {N C : Ac} [Tensor N] {F : AF N C} (A : Active F)
    (X : N) {S R Y : N} (d : IsoA (F (S ⊗ₒ R)) (F (tUnit N)))

def liftBack : IsoA (F ((X ⊗ₒ S) ⊗ₒ R)) (F X) :=
  (F.iso (tAssoc ..)).trans ((A.wlIso X d).trans (F.iso (tRUnit X)))

def back (Y : N) : Mor (F ((X ⊗ₒ S) ⊗ₒ R ⊗ₒ Y)) (F (X ⊗ₒ Y)) :=
  F.map (tAssoc ..).inv ≫ₐ A.wr (liftBack A X d).hom Y

lemma peel (Y : N) :
    back A X d Y = F.map (tAssoc ..).hom ≫ₐ
      A.wl X (F.map (tAssoc ..).inv ≫ₐ A.wr d.hom Y ≫ₐ F.map (tLUnit Y).hom) := by
  have h := A.w_assoc X d.hom Y
  have before :
      (tAssoc (X ⊗ₒ S) R Y).inv ≫ₐ (tAssoc ..).hom ▷ₐ Y ≫ₐ (tAssoc ..).hom =
        (tAssoc ..).hom ≫ₐ X ◁ₐ (tAssoc S R Y).inv := by strings
  have after :
      (tRUnit X).hom ▷ₐ Y = (tAssoc ..).hom ≫ₐ X ◁ₐ (tLUnit Y).hom := by strings
  change F.map _ ≫ₐ A.wr (F.map _ ≫ₐ A.wl X _ ≫ₐ F.map _) _ = _
  rw [A.wr_seq, A.wr_seq, A.wr_passive, A.wr_passive, after, F.map_seq,
      ← Mor.seq_assoc (A.wr _ _), h, Mor.seq_assoc (F.map (tAssoc _ _ _).hom)]
  rw [A.wl_seq, A.wl_seq, A.wl_passive, A.wl_passive]
  simp only [← Mor.seq_assoc, ← F.map_seq]
  simp only [Mor.seq_assoc, before]

lemma pull (c : Mor (F (tUnit N)) (F (R ⊗ₒ Y))) :
    ∃ g, F.map (tRUnit _).inv ≫ₐ A.wl (X ⊗ₒ S) c ≫ₐ back A X d Y = A.wl X g := by
  have suit :
      (tRUnit _).inv ≫ₐ (tAssoc X S _).hom = X ◁ₐ (tRUnit S).inv := by strings
  rw [peel, ← Mor.seq_assoc (A.wl _ c), A.wl_assoc, Mor.seq_assoc,
      ← Mor.seq_assoc, ← F.map_seq, suit, ← A.wl_passive, ← A.wl_seq, ← A.wl_seq]
  exact ⟨_,rfl⟩

end coherence

/-- Clear an auxiliary by testing. -/
public theorem clear (w : e.Power) (rich : e.Rich)
    {S Y : B.N} (K : Sb (e.eval (X ⊗ₒ S)))
    {T : H.C} (h : Mor (e.eval (X ⊗ₒ Y)) T)
    {r η : ℝ} (col : ∀ c, (len H.C).rk (K.incl ≫ₐ e.active.wl X c ≫ₐ h) ≤ r)
    (pos : 0 < η) {u : ℝ} (hu : 0 < u) (norm : B.rank S = 1/u) :
    ∃ L : Sb (e.eval X),
      ((len H.C).sb K - r) * u ≤ (len H.C).sb L ∧
      (len H.C).rk ((w.cyl Y L).incl ≫ₐ h) ≤ r+η := by
  obtain ⟨R,hR⟩ := B.has_rank _ hu.le
  obtain ⟨u₀⟩ := B.iso (X := S ⊗ₒ R) (Y := tUnit B.N)
    (by rw [B.rank_tensor,hR,norm,div_mul_cancel₀ _ hu.ne',B.rank_unit])
  let d : IsoA (e.eval (S ⊗ₒ R)) (e.eval _) := e.view.iso u₀
  let f := back e.active X d Y
  have budget c : (len H.C).rk (K.incl ≫ₐ tap e (X ⊗ₒ S) c ≫ₐ f ≫ₐ h) ≤ r := by
    obtain ⟨g,hg⟩ := pull e.active X d c
    have eq : tap e (X ⊗ₒ S) c ≫ₐ f = e.active.wl X g :=
      (Mor.seq_assoc ..).trans hg
    rw [← Mor.seq_assoc _ f, eq]
    exact col g
  obtain ⟨L,_,sz,cost⟩ := cylinder w rich K _ budget pos
  let lift := liftBack e.active X d
  refine ⟨lift.hom.push (w.cyl R L), ?_, ?_⟩
  · rw [(len _).sb_push_monic lift.hom_monic, w.cyl_sz, hR]
    exact mul_le_mul_of_nonneg_right sz hu.le
  · have swap :
        w.cyl Y (lift.hom.push (w.cyl R L)) = f.push (w.cyl _ L) := by
      change _ = (e.eval.map (tAssoc ..).inv ≫ₐ e.active.wr lift.hom Y).push (w.cyl _ L)
      rw [w.cyl_push, Mor.seq_push, ← w.cyl_assoc, ← Mor.seq_push (e.eval.map _) (e.eval.map _),
        ← e.eval.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_push]
    rw [(len _).rk_incl_seq, swap, ← Mor.seq_push, ← (len _).rk_incl_seq]
    exact cost

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Rectangle
