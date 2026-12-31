module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.Shown

/-!
# Scalar exactness at an ordinary marker
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

attribute [local instance] Podium.minusQ


omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
private theorem scalar_push {C : Ac.{0}} [Abel C] (s : Scalar C) {X} (p : Sb X) :
    (s.app X).push p ≤ p := by
  have e : p.incl ≫ₐ s.app X = s.app _ ≫ₐ p.incl := s.natural _
  apply le_trans _ p.range_incl.le
  nth_rw 1 [← p.range_incl]
  rw [← Mor.range_seq,e]
  exact Mor.range_seq_le ..

variable (h) (r : ((m.script S).theme I).Records)

lemma slit_kernel {W t d : ℝ} (ht : 0 < t) (hd : 0 < d) (e : t + d = W) :
    PIT.Plate.pull ⊥ (slitScalars h r W d) = PIT.Plate.push ⊤ (slitScalars h r W t) := by
  funext i A
  have le : t ≤ W := e ▸ le_add_of_nonneg_right hd.le
  have k := m.A.op.ker_scalar (wn_le ht le) (yearWire h r i A)
  rw [wn_eq ht,wn_eq (ht.trans_le le), ← e,add_sub_cancel_left] at k
  subst W
  exact (Mor.pull_bot _).trans (k.trans (Mor.push_top _).symm)


lemma plateS_le {W u t : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) (o z) (i A) :
    plateS h r W t o z i A ≤ plateS h r W u o z i A := by
  rw [← add_sub_cancel u t]
  rw [plateS_add h r W hu (sub_nonneg.mpr ht)]
  exact scalar_push _ _

private lemma plate_rk (W o z i A) :
    rk (plateAt h r W o z i A) =
      m.armor.B.rank (yearWire h r i A) - gap ⊤ (plateAt h r W o z i A) := by
  rw [gap,top_inf_eq,eq_sub_iff_add_eq,add_sub_cancel,Sb.rk_top]
  exact ((m.armor.eye _).len_eval _).trans
    (by erw [m.armor.scale, one_mul]; rfl)



namespace Permit

variable {h}
variable [SprintKit] [PrintedKit] [Serre.Available.{0}]
  {D : Daylight S} {c : Census} (P : Permit D c h)
  {v : Stay h.plate U y} {x : Qty} {z : ℚ} {o : I → Ribbon m.outpost S}
  {A : I → Tokens} {n : I → Marker}

private def yr (v : Stay h.plate U y) (o : I → Ribbon m.outpost S) (z : ℚ)
    (A : I → Tokens) (n : I → Marker) (i : I) : ℝ :=
  m.armor.B.rank (yearWire h v.r i (A i)) / v.sta.unit n i -
    rk (o i z (v.letters A i)) / v.scale A i

include P

private lemma rate (s : Shown h U v.g v.r x o z) (mark : OrdMark v.sta x A n)
    (W : ℝ) {t : ℝ} (ht : 0 ≤ t) (lt : t < W) :
    Tendsto (fun i => rk (plateS h v.r W t o z i (A i)) / v.sta.unit n i -
      ((W-t)/W) * yr v o z A n i) U.f (𝓝 0) := by
  have p := (P.shown_price s mark (W-t)).neg.const_mul ((W-t)/W)
  rw [neg_zero,mul_zero] at p
  apply p.congr
  intro i
  have e := plateS_length h v.r o z (sub_pos.mpr lt) (sub_le_self W ht) i (A i)
  rw [sub_sub_cancel] at e
  rw [e, plate_rk, yr, v.quote]
  ring!


private lemma balance (v : Stay h.plate U y)
    (s : Shown h U v.g v.r x o z) {W u t d : ℝ}
    (hu : 0 ≤ u) (ut : u < t) (pd : 0 < d) (e : t + d = W) :
    let slit a := plateS h v.r W a o z
    let k := slit u ⊓ PIT.Plate.pull ⊥ (slitScalars h v.r W d)
    OrdLE v.sta x (slit t) k ∧ OrdLE v.sta x k (slit t) := by
  intro slit k
  have tw : t < W := e ▸ lt_add_of_pos_right _ pd
  have le i A : slit t i A ≤ k i A := by
    apply le_inf (plateS_le _ _ hu ut.le ..)
    rw [slit_kernel _ _ (hu.trans_lt ut) pd e]
    exact Mor.push_mono _ le_top
  constructor <;> intro A n a
  · change Tendsto (plateQuote _ (slit t) k A n) _ _
    refine tendsto_const_nhds.congr fun i => ?_
    rw [v.quote, gap_eq_zero.mpr (le ..),zero_div]
  · have L := ((rate P s a W hu (ut.trans tw)).sub
      (rate P s a W (add_nonneg hu pd.le) (e ▸ add_lt_add_left ut d))).sub
      (rate P s a W (hu.trans ut.le) tw)
    rw [sub_zero,sub_zero] at L
    change Tendsto (plateQuote _ k (slit t) A n) _ _
    apply L.congr
    intro i
    have rank : rk (slit (u+d) i (A i)) + rk (k i (A i)) = rk (slit u i (A i)) := by
      dsimp only [slit]
      rw [plateS_add _ _ _ hu pd.le]
      let p := slit u i (A i)
      let f := (slitScalars h v.r W d i).app ((m.armor.eye (Cloud.normalize W)).eval
        (yearWire h v.r i (A i)))
      change rk (f.push p) + rk (p ⊓ f.pull ⊥) = rk p
      rw [Mor.pull_bot]
      exact (len _).sb_push_add f p
    rw [v.quote,gap,inf_eq_right.mpr (le ..),← rank]
    subst W
    ring


lemma cuff (v : Stay h.plate U y) : Cuff h U v.g v.r where
  bottom _ _ := P.shown_bot v
  empty _ _ _ := P.shown_empty v _
  sup := P.shown_sup v
  pre := P.shown_pre (v := v)
  joint s s' := P.shown_joint v s s' _
  stepPair {x W t d e o z} s ht hd he hsum := by
    have b := P.balance v s ht (lt_add_of_pos_right _ hd) he hsum
    dsimp only at b
    rw [plateS_add _ _ _ ht hd.le] at b
    exact b.symm
  knot {x W t o z} s ht lt := by
    rcases ht.eq_or_lt with t0 | pt
    · subst t
      have top : PIT.Plate.push ⊤ (slitScalars h v.r W 0) = ⊤ := by
        funext i A
        change ((m.A.op.scalar _ _).app _).push _ = _
        erw [m.A.op.scalar_nonpos _ le_rfl]
        exact Mor.aid_push _
      rw [plateS_zero, top]
      have le : OrdLE v.sta x (plateAt h v.r W o z) (plateAt h v.r W o z) := by
        intro A n _
        change Tendsto (plateQuote _ _ _ _ _) _ _
        refine tendsto_const_nhds.congr fun i => ?_
        rw [v.quote,gap_eq_zero.mpr le_rfl,zero_div]
      have eq : plateAt h v.r W o z ⊓ ⊤ = plateAt h v.r W o z := by
        funext i A
        exact inf_top_eq _
      rw [eq]
      exact ⟨le,le⟩
    · have e := add_sub_cancel t W
      have b := P.balance v s le_rfl pt (sub_pos.mpr lt) e
      dsimp only at b
      rw [plateS_zero,slit_kernel _ _ pt (sub_pos.mpr lt) e] at b
      exact b


lemma secure : Manacle D h where
  cuff held := P.cuff held.stay
  shown held := P.shows (v := held.stay)

end Permit
end OAI.NumberTheory.Langlands.LatticeModifications.KH
