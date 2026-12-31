module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Compass
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Sheet
import OAI.NumberTheory.Langlands.LFieldFrobenius
import OAI.NumberTheory.Langlands.Cyclo
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-!
# The period arithmetic tower

Use the open normal kernels of the regular representations modulo ℓ^m,
taking Galois closures over ℚ via the envelope construction.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open _root_.NumberField Filter

namespace Sheet

open ArithmeticGeometry.Langlands

variable {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G]
variable {d : ℕ} (S : Sheet E G d) (m : ℕ)

private abbrev Target := Matrix (Axis d) (Axis d) (Word S.K m)

private def mapRegular : G →* S.Target m :=
  (Word.mk m).mapMatrix.toMonoidHom.comp S.regular

private theorem continuous_mapRegular [ContinuousMul G] : Continuous (S.mapRegular m) :=
  continuous_matrix fun i j =>
    Word.continuous_mk.comp (S.continuous_regular.matrix_elem i j)

private theorem mapRegular_one {g : G} (h : S.A g = 1) : S.mapRegular m g = 1 := by
  rw [mapRegular, MonoidHom.comp_apply, S.regular_eq_one.mpr h, map_one]

private theorem map_a {g h : G} (he : S.mapRegular m g = S.mapRegular m h) :
    Word.mk m ∘ S.a g = Word.mk m ∘ S.a h := by
  rw [← S.regular_mul_a_one, ← S.regular_mul_a_one h]
  funext i
  simp only [Function.comp_apply, RingHom.map_mulVec]
  exact congrArg (fun M : S.Target m => M.mulVec (Word.mk m ∘ S.a 1) i) he

private theorem map_trace {g h : G} (he : S.mapRegular m g = S.mapRegular m h) :
    Word.mk m (S.A g).trace = Word.mk m (S.A h).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change Word.mk m ((S.A g).vec (i,i)) = Word.mk m ((S.A h).vec (i,i))
  rw [← S.V_mul_a, ← S.V_mul_a, RingHom.map_mulVec, RingHom.map_mulVec,
    S.map_a m he]

private def bound : ℕ := ((S.ell ^ S.k) ^ Nat.card (Axis d)) ^ Nat.card (Axis d)

private theorem card_target : Nat.card (S.Target m) = S.bound ^ m := by
  change Nat.card (Axis d → Axis d → Word S.K m) = _
  simp only [bound, Fintype.card_fun, Nat.card_eq_fintype_card, Word.card]
  rw [pow_right_comm _ (Fintype.card (Axis d)) m, pow_right_comm _ (Fintype.card (Axis d)) m,
    mul_comm m, pow_mul]

end Sheet

namespace Spread

variable (P : Spread)

private def ι : ClosureHom ℚ P.F := .of (algebraMap ℚ P.F)

private def pair (m : ℕ) :=
  (P.first.mapRegular m).prod (P.second.mapRegular m)

private def kernel (m : ℕ) : OpenSubgroup (AbsGal P.F) :=
  ⟨(P.pair m).ker, (isOpen_discrete {1}).preimage <|
    (P.first.continuous_mapRegular m).prodMk (P.second.continuous_mapRegular m)⟩

private theorem normal (m : ℕ) : (P.kernel m).toSubgroup.Normal :=
  (P.pair m).normal_ker

private theorem index (m : ℕ) :
    (P.kernel m).toSubgroup.index ≤ (P.first.bound * P.second.bound) ^ m := by
  rw [mul_pow, ← P.first.card_target, ← P.second.card_target, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective
    (fun g : AbsGal P.F ⧸ (P.pair m).ker => P.pair m g.out)
  intro g h he
  dsimp only at he
  rw [← g.out_eq', ← h.out_eq', QuotientGroup.eq]
  rw [MonoidHom.mem_ker, map_mul, ← he, ← map_mul, inv_mul_cancel, map_one]

private def core (m : ℕ) : GField := P.ι.envelope (P.kernel m)

private def field (m : ℕ) : GField :=
  P.core 1 ⊔ P.core m ⊔ GField.cyclo (P.p ^ (m+1))

private theorem detects (m : ℕ) {K : GField} (h : P.core m ≤ K)
    {g j} (he : K.proj (P.ι.galMap g) = K.proj (P.ι.galMap j)) (s) :
    (P.sheet s).mapRegular m g = (P.sheet s).mapRegular m j := by
  have hker : g * j⁻¹ ∈ (P.pair m).ker := P.ι.mem_of_proj_eq _ h he
  have hp : P.pair m g = P.pair m j := by
    rw [show g = g * j⁻¹ * j by simp, map_mul, MonoidHom.mem_ker.mp hker, one_mul]
  cases s
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp

private theorem degree : ∃ D : ℕ, ∀ m, (P.field m).d ≤ D ^ (m + 1) := by
  let n := Module.finrank ℚ P.F
  let b := P.first.bound * P.second.bound + 1
  refine ⟨(P.core 1).d * (b*n)^n * P.p, fun m => ?_⟩
  have h : (P.core m).d ≤ ((b*n)^n)^(m+1) := by
    refine (P.ι.d_envelope_le _ (P.normal m)).trans ?_
    rw [pow_right_comm (b*n), mul_pow b]
    refine Nat.pow_le_pow_left (Nat.mul_le_mul ((P.index m).trans ?_)
      (Nat.le_self_pow (by omega : m+1 ≠ 0) _)) n
    exact (Nat.pow_le_pow_left (Nat.le_succ _) m).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ m))
  rw [mul_pow, mul_pow, field]
  have hs (K L : GField) : (K ⊔ L : GField).d ≤ K.d * L.d := by
    rw [GField.toLField_sup]
    exact LField.d_sup_le ..
  refine (hs ..).trans (Nat.mul_le_mul ((hs ..).trans (Nat.mul_le_mul (Nat.le_self_pow
    (by omega) _) h)) ?_)
  rw [GField.d_cyclo]
  exact Nat.totient_le _

private theorem base_F : LField.of P.ι ≤ (P.core 1).toLField :=
  P.ι.of_le_envelope _

private theorem base_le (m) : P.core 1 ≤ P.field m :=
  le_sup_left.trans le_sup_left

private theorem ram (m) (w : FinPlace (P.field m)) (hp : w.p.val = P.p) :
    P.p ^ m ∣ w.ramIdx ℚ :=
  w.pow_dvd_ramIdx (p := ⟨P.p,Fact.out⟩) (Subtype.ext hp) le_sup_right

private theorem lifts {K : Type} [Field K] [NumberField K] {R : FinPlace K → Prop}
    (h : ∀ᶠ w in cofinite, R w) :
    ∀ᶠ q in cofinite, ∀ w : FinPlace K, w.p = q → R w := by
  rw [eventually_cofinite] at *
  refine (h.image FinPlace.p).subset (fun q hq => ?_)
  by_contra hn
  exact hq (fun w hw => by_contra (fun hh => hn ⟨w, hh, hw⟩))

private theorem unram (h : P.GoodTrace) :
    ∀ᶠ q in cofinite, ∀ m, (FinPlace.ratEquiv.symm q).Unram (P.field m) := by
  rcases h with ⟨_, _, hv⟩
  filter_upwards [lifts hv, lifts (FinPlace.eventually_ramIdx ℚ (LField.of P.ι).normal),
    eventually_cofinite_ne (⟨P.p,Fact.out⟩ : Nat.Primes)] with q hq hr hp m
  set v := FinPlace.ratEquiv.symm q
  have hvq : v.p = q := FinPlace.p_ratEquiv_symm _
  have hn : v.Unram (LField.of P.ι).normal :=
    fun w hw => hr w (by rw [← hvq, ← hw, w.p_restrict])
  have hcore (i : ℕ) : v.Unram (P.core i) := by
    refine P.ι.unram_envelope _ (P.normal i) v hn (fun w hw g hg => MonoidHom.mem_ker.mpr ?_)
    have he (s) := (P.sheet s).mapRegular_one i ((hq w (hw.trans hvq)).1 s g hg)
    exact Prod.ext (he false) (he true)
  rw [field, GField.unram_sup, GField.unram_sup]
  refine ⟨⟨hcore 1, hcore m⟩, FinPlace.unram_cyclo v ?_⟩
  rw [hvq]
  exact fun hd => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property Fact.out).mp
    (q.property.dvd_of_dvd_pow hd)))

private theorem exists_compass (h : P.GoodTrace) : Nonempty (Compass P) := by
  obtain ⟨D, hd⟩ := P.degree
  obtain ⟨C,hC,hv⟩ := h
  let hf := eventually_cofinite.mp ((P.unram ⟨C,hC,hv⟩).and (lifts hv))
  have hout (q) (hq : q ∉ hf.toFinset) := not_not.mp (mt hf.mem_toFinset.mpr hq)
  refine ⟨{
    emb := P.ι
    base := P.core 1
    field := P.field
    bad := hf.toFinset
    base_F := P.base_F
    le := P.base_le
    near := fun he s => congrFun ((P.sheet s).map_a 1 (P.detects 1 le_rfl he s))
    D := D
    degree := hd
    ram := P.ram _
    unram := fun m q hq => (hout q hq).1 m
    C := C+1
    C_pos := by positivity
    trace := ?_ }⟩
  intro m w hw g hg
  obtain ⟨hur, hgood⟩ := hout w.p hw
  have he := P.base_F.trans (GField.toLField_le.mpr (P.base_le m))
  let v := w.restrict (LField.map he).base
  obtain ⟨hq, σ, hσ⟩ := w.frobenius_label he (hur m w w.restrict_rat) ⟨g,hg⟩ v rfl
  obtain ⟨t,ht,ht'⟩ := (hgood v (w.p_restrict _)).2 (hq.symm ▸ w.p.property)
  rw [hq] at ht
  refine ⟨t,fun σ => (ht σ).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    fun s => ?_⟩
  rw [(P.sheet s).map_trace m (P.detects m (le_sup_right.trans le_sup_left)
        (hg.trans hσ.symm) s),
    map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left,
    ht' s _ (AbsGal.degree_aFrob _)]
  rfl

end Spread

public theorem compassAPI : CompassAPI := Spread.exists_compass

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
