module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Flexible
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Receipt

/-!
# Through all prices: comparing packets to flat cuts

Supplement to the Duration bridge. Compare one pose at a time;
stronger conclusion (rank distance, through relative error uniform
in price). Window enclosing the packet need not be tied to duration,
only the requested price. Then extend to finite joins.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open CategoryTheory.Langlands

open EN ArithmeticIntersections Arith Filter

variable [HaveSys] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} [(B.prime p).Central]
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
variable (f : Festival B T R) (r : Station I l y) (A : Badges)

abbrev singLab (e : EncoreSeat (B.prime p)) (i) :=
  singRow f e (r.lab R ⊤ A i)

def Stamped (d : I → Badge → ℝ) (h : ℝ) (i) (x : r.poses A i) (δ : ℝ) : Prop :=
  ∀ (e : EncoreSeat (B.prime p)),
    read f e (rectangle f r A d i x) ≤ 0 ∧
    ∀ {W w}, 0 ≤ W → w ≤ W → w ≤ h →
      rdist (packet 0 (read f e (rectangle f r A d i x)) w)
          (cash (singLab f r A e i) (genTail W w (r.cut (vox f e) ⊤ A i x))) ≤
        δ * max w 0

def Thin (U : UFrame I) : Prop :=
  ∀ ⦃H : I → ℝ⦄ ⦃d⦄, (∀ᶠ i in U.f, 0 < H i) → Flexible r A U H d →
    ∀ n ε, 0 < ε → ∀ᶠ i in U.f, ∀ x, r.Allows A n i x →
      Stamped f r A d (H i) i x (ε * ((⊤ : Reserve).mass A (r.micro i) * (r.s i).weight A))

omit [VelocityKit] [B.R.NeutralTensor] in
lemma singLab_dim (e : EncoreSeat (B.prime p)) (i) : (singLab f r A e i).dim = 1 :=
  (e.s.rows.row_dim _).trans (f.lift.dim ..)

variable [Complete B.R]

omit [VelocityKit] [B.R.NeutralTensor] in
lemma read_offer (e : EncoreSeat (B.prime p)) (d b a i) :
    read f e (offer f r A d b a i) =
      choosePile 0 (a i) (fun x => read f e (rectangle f r A d i x))
        (fun x => b ⟨i,x⟩) := by
  rw [read, rep_offer, choosePile_map _ (e.s.emb.map_sup)
    (e.s.emb.map_shift), e.s.emb.map_zero]
  rfl

lemma stamp_offer {a : ArrayOf r A} {d h i} {δ : ℝ}
    (δn : 0 ≤ δ) (hx : ∀ x ∈ a i, Stamped f r A d h i x δ)
    (e : EncoreSeat (B.prime p))
    {W w} (hw : 0 ≤ w) (hW : w ≤ W) (hwh : w ≤ h)
    {b : Menu r A} (hb : ∀ x ∈ a i, b ⟨i,x⟩ ≤ w) :
    rdist (read f e (offer f r A d b a i))
        (cash (singLab f r A e i)
          ((a i).sup fun x => genTail W (b ⟨i,x⟩) (r.cut (vox f e) ⊤ A i x))) ≤
      ((a i).card * δ) * w := by
  rw [read_offer, cash_pile _ (hw.trans hW), rdist]
  unfold choosePile
  refine le_trans (add_le_add (gap_pile ..) (gap_pile ..)) ?_
  rw [← Finset.sum_add_distrib, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x mem => ?_
  have le := hb x mem
  exact ((hx x mem e).2 (hw.trans hW) (le.trans hW) (le.trans hwh)).trans
    (mul_le_mul_of_nonneg_left (max_le le hw) δn)

lemma Thin.offers {U : UFrame I} (thin : Thin f r A U)
    {a} (ha : a ∈ arrays f r A U) {ε : ℝ} (he : 0 < ε)
    {H : I → ℝ} {d} (hp : ∀ᶠ i in U.f, 0 < H i) (flex : Flexible r A U H d) :
    ∀ᶠ i in U.f, ∀ (e : EncoreSeat (B.prime p)), ∀ {W w}, 0 ≤ w → w ≤ W → w ≤ H i →
      ∀ {b : Menu r A}, (∀ x ∈ a i, b ⟨i,x⟩ ≤ w) →
      rdist (read f e (offer f r A d b a i))
          (cash (singLab f r A e i)
            ((a i).sup fun x => genTail W (b ⟨i,x⟩) (r.cut (vox f e) ⊤ A i x))) ≤
        ε * unit f r A i * w := by
  obtain ⟨n, k, ha⟩ := ha
  let capK := max k 1
  have kp : 0 < capK := zero_lt_one.trans_le (le_max_right ..)
  have de : 0 < ε / capK := by positivity
  filter_upwards [ha, thin hp flex n (ε / capK) de] with i ha hi
  intro e W w hw hW hwh b hb
  refine (stamp_offer f r A ?_ (fun x hx => hi x (ha.1 x hx)) e hw hW hwh hb).trans ?_
  · positivity
  apply mul_le_mul_of_nonneg_right _ hw
  rw [mul_left_comm, Reserve.top_mass]
  have up : 0 < unit f r A i := Station.unit_pos ..
  refine le_trans (mul_le_mul_of_nonneg_left
    (ha.2.trans (mul_le_mul_of_nonneg_right (le_max_left k 1) up.le)) de.le) ?_
  rw [← mul_assoc, div_mul_cancel₀ _ kp.ne']

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
