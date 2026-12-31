module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Vapor
public import Mathlib.Algebra.Order.BigOperators.Expect
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Coil
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.BathOps

/-! Supplying the organ settings with the digit marker. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Finset
open scoped BigOperators

open Classical in
def fault (A : Alphabet) (P : A → Prop) : ℝ :=
  letI := Fintype.ofFinite A
  𝔼 x, if P x then (0:ℝ) else 1

def sparse {S} (T : Thermal S) (s : Scale) : Rare :=
  fun B k => T.mass B ≤ s.M^225 ∧
    fault B (fun x => k x = x) ≤ Real.exp (-(s.M^82))

def Supple {S} (T : Thermal S) (s : Scale) : Prop :=
  ∀ A t, |t| ≤ s.M^1000 →
    Calm S.toRack (sparse T s) (T.heat A t) (1/s.M^1200)

variable {A B Y : Alphabet}

lemma fault_chart (P : A → Prop) {X : Type} [Fintype X] (e : X ≃ A) :
    fault A P = 𝔼 x, @ite _ (P (e x)) (Classical.propDecidable _) (0:ℝ) 1 := by
  unfold fault
  let := Fintype.ofFinite A
  symm
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

lemma fault_port (P : Y → Prop) (p : Port Y A) :
    fault A (fun x => P (p.get x)) = fault Y P := by
  obtain ⟨B,k,rfl⟩ := p.exists_gate
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite B
  let e : Y × B ≃ A := k.toEquiv
  have h (i : Y × B) : ((Port.left Y B).trans k.port).get (e i) = i.1 :=
    congrArg (fun u : Y.prod B => u.1) (k.symm_apply_apply i)
  rw [fault_chart _ e, fault_chart _ (Equiv.refl Y), ← univ_product_univ, expect_product]
  apply expect_congr rfl
  intro y _
  refine Eq.trans ?_ (Fintype.expect_const (ι := B) _)
  apply expect_congr rfl
  intro z _
  exact congrArg (fun t => @ite _ (P t) (Classical.propDecidable _) (0:ℝ) 1) (h (y,z))

lemma fault_cap (P : A → B → Prop) {e : ℝ} (h : ∀ b, fault A (fun a => P a b) ≤ e) :
    fault (A.prod B) (fun x => P x.1 x.2) ≤ e := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [fault_chart _ (Equiv.refl (A × B)), ← univ_product_univ, expect_product, expect_comm]
  exact expect_le univ_nonempty (fun _ _ => h _)

lemma fault_residual [AddCommGroup Y] [AddCommGroup B]
    (p : Port Y A) (r : Y → B) (f : B → B) (c : B → Y) {e : ℝ}
    (h : ∀ z, fault Y (fun y => r (y + c z) = r y + f z) ≤ e) :
    fault _ (fun x => residual p r f c x = x) ≤ e := by
  let P (x : Y.prod B) := r (x.1 + c x.2) = r x.1 + f x.2
  have eq : (fun x => residual p r f c x = x) =
      (fun x => P (((p.prod (.refl B)).trans (.left _ B)).get x)) := by
    funext x
    rcases x with ⟨⟨y,z⟩,w⟩
    simp [residual, shove_apply, P]
    erw [Prod.mk.injEq]
    simp [sub_eq_zero]
  rw [eq, fault_port]
  exact fault_cap _ h

variable {g : Geo} {R : Type} [CommRing R] [Finite R] [AddCommGroup Y]

abbrev rackOrgan (T : Thermal g.S) (s : Scale) (d : DigitPack R)
    (r : g.Addr → Y → d.Solo) (c : g.Addr → d.Solo → Y) : Organ g where
  T := T
  Y := Y
  B := d.Solo
  row := r
  col := c
  d := T.bathSolo d
  q := sparse T s

lemma rackOrgan_sound (T : Thermal g.S) (s : Scale) (d : DigitPack R)
    (r : g.Addr → Y → d.Solo) (c : g.Addr → d.Solo → Y)
    (hm : 1024 ≤ s.M) (hd : (d.D:ℝ) = s.M^100+1)
    (hy : T.mass Y ≤ s.M) (hb : T.mass d.Solo ≤ 1) (su : Supple T s)
    {S} (match_ok : ∀ {L H}, s.Low L → s.High H →
      ∀ w : Crossing g, Crossing.OK S L H w →
        ∃ z : d.S, ∀ t : d.Solo,
          fault Y (fun y => r w.low (y + c w.high t) = r w.low y + z*t)
          ≤ Real.exp (-(s.M^82))) :
    (rackOrgan T s d r c).Sound s S := by
  refine ⟨hy,by growth [hb,hm],⟨_,?_,T.hum_lag d.strip⟩, ?_, ?_, ?_,
    fun _ _ h => T.bathSolo_ctrl d _ _ h, ?_, ?_⟩
  · growth [hm, hd, hb, T.lagVar_le d.strip]
  · exact fun t h => (su _ t h).mono (by growth [hm])
  · exact (T.calm_bathSolo d fun p =>
      (su _ 1 (by growth [hm])).run p).mono (by growth [hm,hd])
  · intro t
    change T.lag d.strip + T.heat d.Solo t + T.heat d.Solo (-t) = T.lag d.strip
    rw [T.lag_cycle, add_neg_cancel, T.zero, add_zero]
  · intro i
    change g.S.run (pluck (.refl Y) (r i)).port
        (g.S.screen.adjoin (T.heat _ (s.M^100+1)) (T.bathSolo d)) =
      g.S.screen.adjoin (T.heat _ (s.M^100+1)) (T.bathSolo d)
    rw [← hd]
    exact T.hit_bathSolo d (r i) _ (fun _ _ => rfl)
  · intro L H hl hh w hw A p ha
    obtain ⟨z,h⟩ := match_ok hl hh w hw
    refine ⟨_, T.bathSolo_shove d z, ?_, fault_residual _ _ _ _ h⟩
    change T.mass ((A.prod d.Solo).prod d.Solo) ≤ _
    change T.mass A ≤ _ at ha
    rw [T.mass_prod,T.mass_prod]
    growth [ha,hb,hm]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
