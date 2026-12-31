module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MixTrip

/-!
# Extending denominators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune

open _root_.OAI.NumberTheory.Langlands.Witt Gauge
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {d : ℝ} {b : ℤ}

open Filter

lemma eventually_denom (x : C.Tune F.osc) (d : ℝ) : ∀ᶠ b in atTop, x.Denom d b := by
  have ht (j) : ∀ᶠ b in atTop, ((C.tag j).z⁻¹).val ∈ F.mixFil d (-b) := by
    obtain ⟨a,ha⟩ := Frame.exists_fil ((C.tag j).z⁻¹).val (d / Real.log R.p)
    filter_upwards [eventually_ge_atTop (-a)] with b hb
    exact F.mixFil_anti le_rfl (by omega) ha
  filter_upwards [eventually_all.mpr ht,
    eventually_all.mpr (fun i => MatFamily.eventually_mix (F:=F) (matrix (x.close i)) d),
    eventually_all.mpr (fun i => MatFamily.eventually_mix (F:=F) (matrix (x.close i)⁻¹) d)]
    with b h k l
  exact ⟨h,k,l⟩

lemma raise_debt (x : C.Tune F.osc) (hb : 0 ≤ b) (i) (n : ℕ) (hd : 0 ≤ d)
    (ht : C.Bond d b) (hx : Debt F (d / R.p^n) (x.close i) b) :
    Debt F d (x.close i) (b + n * S.fee b) := by
  have hp : 1 < (R.p : ℝ) := by exact_mod_cast (Fact.out : R.p.Prime).one_lt
  induction n generalizing d with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',div_mul_eq_div_div] at hx
    have h := ih (by positivity) (fun j =>
      F.mixFil_anti (div_le_self hd hp.le) le_rfl (ht j)) hx
    have := h.frob R.σ
    rw [mul_div_cancel₀ _ (by linarith)] at this
    rw [close,(x i).lang,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact this.mul (debt_trip x ht hb i)

lemma widen_denom (y : C.Tune F.osc) (hd : 0 < d)
    (hb : 0 ≤ b) (cost : C.Bond d b) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1/r ≤ (R.p:ℝ)^n)
    (h : ∀ i, ∃ x, Debt F d x b ∧ Coset.Close (F.depth (r*d)) (Coset.mk _ x)
      ((y i).string.lat (Fin.last _))) :
    y.Denom d (b+n*S.fee b) := by
  have hp : 1 < (R.p : ℝ) := by exact_mod_cast (Fact.out : R.p.Prime).one_lt
  have le : d / R.p^n ≤ r * d := by
    rw [div_le_iff₀ (by positivity),mul_comm r d,mul_assoc,mul_comm r]
    exact le_mul_of_one_le_right hd.le ((div_le_iff₀ hr).mp hn)
  have hy (i) : Debt F d (y.close i) (b+n*S.fee b) := by
    apply y.raise_debt hb i n hd.le cost
    obtain ⟨_,hi,s⟩ := h i
    rw [Tags.Framed.string_lat,← (y i).mk_close] at s
    exact (hi.shrink (div_le_self hd.le (one_le_pow₀ hp.le))).coset
      (s.mono (F.depth_anti le))
  have nn : 0 ≤ n*S.fee b := mul_nonneg (by omega) (S.fee_nonneg hb)
  exact ⟨fun j => F.mixFil_anti le_rfl (by omega) (cost j),
    fun i => (hy i).1,fun i => (hy i).2⟩

lemma extend_denom (x : C.Tune F.osc) (D r : ℝ) (hr : 0 < r) :
    ∃ b, ∀ {C' : Scene S F} (y : C'.Tune F.osc) {d}, 0 < d → d ≤ D →
      C.TagsNear C' d →
      (∀ i, Coset.Close (F.depth (r * d))
        ((x i).string.lat (Fin.last _)) ((y i).string.lat (Fin.last _))) →
      y.Denom d b := by
  have hp : 1 < (R.p : ℝ) := by exact_mod_cast (Fact.out : R.p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / r) hp
  obtain ⟨b,hb,hx⟩ := ((eventually_ge_atTop 0).and (eventually_denom x D)).exists
  refine ⟨b+n*S.fee b, ?_⟩
  intro C' y d hd hD ht h
  have hx' := hx.weaken_debt hD le_rfl
  have cost : C'.Bond d b := Bond.near hx'.tag ht
  apply y.widen_denom hd hb cost hr hn.le
  intro i
  refine ⟨_,⟨hx'.close i,hx'.inv i⟩,?_⟩
  rw [close,(x i).mk_close]
  exact h _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune
