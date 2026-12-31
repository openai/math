module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Growth
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Decoder

/-! # Recovering the rational gauge and small discrepancy -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Matrix Period MGL
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {s : Bool}

namespace Plate

variable (X Y : l.Plate a s)

abbrev retTrack (d : S.Dial) (m : ℤ) : Period S.Main := X.period d none m

lemma retTrack_real (d m) :
    (X.retTrack d m).real = (S.infinityW (X.adjusted d) * swell _ (.ofAdd d.mainScale))⁻¹ := by
  rw [← swell_comm]
  exact X.main_real d

/-- Period alignment, up to archimedean error `ε`. -/
def Evidence (d : S.Dial) (m : ℤ) (ε : ℝ) (g : MGL S.n F) : Prop :=
  ∃ D : Matrix S.Main S.Main ℚ,
    (X.retTrack d m).Carry (Y.retTrack d (-m)) D ∧
    ‖1 - (X.retTrack d m).transR (Y.retTrack d (-m)) D‖ ≤ ε ∧
    (S.W (rat g)).val = D.map (algebraMap ℚ _)

end Plate

variable [HaveRep] (l)


local notation "N" => Fintype.card S.Main

lemma retrieve (n : ℕ) (m : ℤ) (B : ℝ) {K} (hK : IsCompact K) :
    ∃ A ≥ (1 : ℝ), ∃ e : ℕ, ∀ {a s} {X Y : l.Plate a s}, X.Thick n → Y.Thick n →
      finite X.h ∈ K → finite Y.h ∈ K → detNorm X.h = 1 → detNorm Y.h = 1 →
      ∀ {H r δ : ℝ}, 1 ≤ H → MGL.height X.h ≤ H → MGL.height Y.h ≤ H →
      A * H^e ≤ r → 0 < δ → A * H^e * δ ≤ 1 →
      ∀ {t : S.clock.Color} {v}, ‖t‖ ≤ B →
        (X.retTrack (S.dial t v) m).PositiveTest (Y.retTrack (S.dial t v) (-m)) r δ →
        ∃ g, X.Evidence Y (S.dial t v) m (2*((N+1)*δ)/r) g := by
  obtain ⟨ps,hps,hrec⟩ := S.rep.recognition
  obtain ⟨D,hD,hD'⟩ := l.reserve_bases hK m
  obtain ⟨E,hE,hE'⟩ := l.reserve_bases hK (-m)
  let G := D ∪ E
  have : Finite G := (hD.union hE).to_subtype
  obtain ⟨e,hdecode⟩ := decode (Subtype.val (p := (· ∈ G))) ps
  obtain ⟨C,hC,hg⟩ := l.bid_growth n B
  obtain ⟨L,hL⟩ := ((hD.union hE).image (fun g => bid (castQ ℝ g))).bddAbove
  let M := max (4*(N+1) : ℝ) (max C (C * L))

  have hm : 4*(N+1:ℝ) ≤ M := le_max_left ..
  have hm' : 1 ≤ M := by linarith [show (0:ℝ) ≤ N by positivity]
  refine ⟨M^(e+1),one_le_pow₀ hm',e+1,?_⟩
  intro a s X Y xn yn xk yk xd yd H r δ hH xh yh hr hp hd t v ht test
  let c := S.dial t v
  let T := M * H
  have ht' : 1 ≤ T := one_le_mul_of_one_le_of_one_le hm' hH
  have tt : 4*(N+1:ℝ) ≤ T := hm.trans (le_mul_of_one_le_right (by positivity) hH)
  rw [← mul_pow] at hr hd
  have tr : T ≤ r := (le_self_pow₀ ht' (Nat.succ_ne_zero _)).trans hr
  have td : T^e * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht' (Nat.le_succ _)) hp.le).trans hd
  let P := X.retTrack c m
  let Q := Y.retTrack c (-m)
  have pB : bid P.real ≤ C * H := (hg X xn xd ht v none).trans
    (mul_le_mul_of_nonneg_left xh hC.le)
  have qB : bid Q.real ≤ C * H := (hg Y yn yd ht v none).trans
    (mul_le_mul_of_nonneg_left yh hC.le)
  have ct : C * H ≤ T :=
    mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity)
  have bt {U} (hb : bid U.real ≤ C * H) {g} (hu : g ∈ G) :
      bid ((std S.Main).trans U g) ≤ T := by
    rw [Period.trans,real_std,inv_one,mul_one]
    calc
      _ ≤ _ := bid_mul ..
      _ ≤ C * H * L := mul_le_mul hb (hL (Set.mem_image_of_mem _ hu))
        (bid_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)
  have hw : Q.real⁻¹ * P.real =
      S.infinityW (Y.adjusted c * (X.adjusted c)⁻¹) := by
    dsimp only [P,Q]
    rw [X.retTrack_real,Y.retTrack_real,map_mul,map_inv]
    group
  obtain ⟨d,h₁,h₂,h₃⟩ := hdecode (P := P) (Q := Q) tt tr hp td
    (((le_max_left ..).trans pB).trans ct) (((le_max_right ..).trans qB).trans ct) (by
      rw [← Units.val_mul,hw]
      exact fun p hp => hps p hp _) (by
      obtain ⟨u,hu,h⟩ := hD' X xk c
      exact ⟨⟨u,.inl hu⟩,h,(le_max_left ..).trans (bt pB (.inl hu))⟩) (by
      obtain ⟨u,hu,h⟩ := hE' Y yk c
      exact ⟨⟨u,.inr hu⟩,h,(le_max_right ..).trans (bt qB (.inr hu))⟩) test
  obtain ⟨g,h⟩ := (hrec d h₃).2
  exact ⟨g,d,h₁,h₂,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
