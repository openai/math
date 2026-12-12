module

public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
public import OAI.Algebra.PowerSeries.Derivation
import OAI.NumberTheory.Transcendence.Schanuel.Osculation.Commutators
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Scalar detection and finite path tests

If the leading column detects scalars under conjugation, a compatible connection yields
finitely many path tests constraining the constant coefficient of the output.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open Matrix PowerSeries OAI.Algebra.PowerSeries

variable {K : IntermediateField ℚ ℂ}
variable {I α : Type} [Fintype I]

/-- Conjugates bounded on the leading column detect scalars. -/
def DetectsScalars (m : ℕ) [DecidableEq I] (deg : I → ℕ) (H G : α → Matrix I I K⟦X⟧)
    (i₀ : I) : Prop :=
  ∀ T : Matrix I I ℂ⟦X⟧,
    (∀ a i, m < deg i → ((H a).map Osculation.lift * T * (G a).map Osculation.lift) i i₀ = 0) →
    ∃ b : ℂ⟦X⟧, T = b • 1

variable {m : ℕ} {deg : I → ℕ} {H G : α → Matrix I I K⟦X⟧} {i₀ : I}

def Small (deg : I → ℕ) (m : ℕ) (A : Matrix I I K⟦X⟧) (x : I → K⟦X⟧) : Prop :=
  ∀ i, m < deg i → (A *ᵥ x) i = 0

private def trial (m : ℕ) (deg : I → ℕ) (H : α → Matrix I I K⟦X⟧) : TestFamily K I m where
  eye := {p | ∃ a, Small deg 0 (H a) p.1 ∧ ∃ i, m < deg i ∧ p.2 = (H a).map Osculation.lift i}
  smul := by
    rintro v r ⟨a,h,p⟩ b
    exact ⟨a, fun i hi => by rw [mulVec_smul,Pi.smul_apply,h i hi,smul_zero], p⟩
  slopes := Set.range logSlope
  rich k := ⟨_, Set.mem_range_self k, constant_logSlope k⟩
  localParameter := ⟨_, Set.mem_range_self (-1), by simp [constant_logSlope], by
    norm_num [coeff_one_logSlope]⟩

private lemma as_screen (t : (trial m deg H).Test) :
    ∃ s : PathTest K I α m, s.good H deg ∧
      ∀ T, s.pass H deg T → t.holds T := by
  cases t with
  | eye v r ok =>
    obtain ⟨a,hi,i,lt,eq⟩ := ok
    change r = _ at eq
    subst r
    refine ⟨⟨v,0,some a⟩, by simp [PathTest.good]; exact hi, fun T p => ?_⟩
    simp only [PathTest.pass,PathTest.accept,Function.comp_apply,PathTest.input_false] at p
    exact p i lt
  | cube v a ok =>
    simp only [TestFamily.Test.holds]
    choose b hb using ok
    obtain rfl : a = logSlope ∘ b := (funext hb).symm
    exact ⟨⟨v,b,none⟩, by simp [PathTest.good], fun _ p => p⟩

private lemma detects [DecidableEq I] (glass : DetectsScalars m deg H G i₀)
    (prod : ∀ a, H a * G a = 1) (zero : deg i₀ = 0) :
    (trial m deg H).Detects := by
  intro T h t
  let M : Matrix I I ℂ⟦X⟧ := of fun i j => T (Pi.single j 1) i
  have eq v : T v = M *ᵥ (Osculation.lift ∘ v) := by
    have sum : v = ∑ j, v j • Pi.single j 1 := by
      funext i; simp [Pi.single_apply]
    conv_lhs => rw [sum,map_sum]
    funext i
    simp [h,M,mulVec,dotProduct,mul_comm]
  suffices ∃ b : ℂ⟦X⟧, M = b • 1 by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,fun v => by rw [eq,hb,smul_mulVec,one_mulVec]⟩
  apply glass M
  intro a i hi
  change (( (H a).map Osculation.lift * M ) *ᵥ (Osculation.lift ∘ (G a).col i₀)) i = _
  rw [← mulVec_mulVec, ← eq]
  apply t
  refine ⟨a, ?_,i,hi,rfl⟩
  intro j hj
  change (H a * G a) j i₀ = _
  rw [prod, Matrix.one_apply, ite_eq_right]
  rintro rfl; omega

theorem DetectsScalars.finiteTests [DecidableEq I] (glass : DetectsScalars m deg H G i₀)
    (prod : ∀ a, H a * G a = 1) (zero : deg i₀ = 0)
    {ι : Type} [Finite ι] (c : Coords K I ι)
    (trans : ∀ a d v, Small deg d (H a) v →
      ∀ i, Small deg (d+1) (H a) (c.op i v))
    (e : I → K⟦X⟧) (J : Submodule ℂ (I → ℂ))
    (aim : ∀ w, w.length ≤ m → constant (Osculation.lift ∘ c.word w e) ∈ J) :
    FiniteTests m H deg e (· ∈ J) := by
  classical
  have pass (w) (le : List.length w ≤ m) (v r) (ok : (v,r) ∈ (trial m deg H).eye) :
      r ⬝ᵥ (Osculation.lift ∘ c.word w v) = 0 := by
    obtain ⟨a,p,i,hi,eq⟩ := ok
    change r = _ at eq
    subst r
    have s : Small deg w.length (H a) (c.word w v) := by
      clear le
      induction w with
      | nil => exact p
      | cons i _ ih => exact trans _ _ _ ih i
    change ((H a).map Osculation.lift *ᵥ (Osculation.lift ∘ c.word w v)) i = _
    rw [← RingHom.map_mulVec, s i (le.trans_lt hi),map_zero]
  obtain ⟨F,force⟩ := TestFamily.finite_force _ (detects glass prod zero) c pass e J aim
  choose s good works using fun t : (trial m deg H).Test => as_screen t
  exact ⟨F.image s,by simpa using fun t (_ : t ∈ F) => good t,fun T h =>
    force T fun t ht => works t T (h _ (Finset.mem_image_of_mem _ ht))⟩

namespace DetectsScalars

def covDeriv {R : Type*} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)
    (M : Matrix I I R) : Module.End ℚ (I → R) where
  toFun v := D ∘ v - M *ᵥ v
  map_add' v w := by funext; simp [mulVec_add]; abel
  map_smul' b v := by funext; simp [mulVec_smul,smul_sub]

lemma covDeriv_smul {R : Type*} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)
    (M : Matrix I I R) (b : R) (v) :
    covDeriv D M (b • v) = b • covDeriv D M v + D b • v := by
  funext; simp [covDeriv, mulVec_smul,D.leibniz]; ring

/-- In frame H, the transformed connection increases degree by at most one. -/
def Compatible (deg : I → ℕ) (H : Matrix I I K⟦X⟧)
    {R : Type*} [CommSemiring R] [Algebra R K] (D : Derivation R K⟦X⟧ K⟦X⟧)
    (M : Matrix I I K⟦X⟧) : Prop :=
  ∃ N : Matrix I I K⟦X⟧,
    (∀ i j, deg j + 1 < deg i → N i j = 0) ∧
    H.map D = N * H - H * M

lemma Compatible.small {H : Matrix I I K⟦X⟧}
    {D : Derivation ℚ K⟦X⟧ K⟦X⟧} {M} (travel : Compatible deg H D M)
    {d v} (small : Small deg d H v) :
    Small deg (d+1) H (covDeriv D M v) := by
  obtain ⟨N,bound,eq⟩ := travel
  have leib : D ∘ (H *ᵥ v) = H *ᵥ (D ∘ v) + H.map D *ᵥ v := by
    funext
    simp [mulVec,dotProduct,D.leibniz,Finset.sum_add_distrib,mul_comm]
  have trans : H *ᵥ covDeriv D M v = D ∘ (H *ᵥ v) - N *ᵥ (H *ᵥ v) := by
    change H *ᵥ (D ∘ v - M *ᵥ v) = _
    rw [mulVec_sub,leib,eq,sub_mulVec,mulVec_mulVec,mulVec_mulVec]
    abel
  intro i hi
  rw [trans, Pi.sub_apply, Function.comp_apply, small i (by omega), map_zero,
    sub_eq_zero]
  symm
  change ∑ j, N i j * _ = _
  apply Finset.sum_eq_zero
  intro j _
  by_cases p : d < deg j
  · rw [small j p,mul_zero]
  rw [bound i j (by omega),zero_mul]

lemma covDeriv_C (D : Derivation ℚ K K) (M : Matrix I I K) (x) :
    covDeriv (coeffDeriv D) (M.map C) (C ∘ x) = C ∘ covDeriv D M x := by
  funext
  simp [covDeriv, coeffDeriv_C, mulVec,dotProduct]

theorem via_connection [DecidableEq I] (glass : DetectsScalars m deg H G i₀)
    (prod : ∀ a, H a * G a = 1) (zero : deg i₀ = 0)
    (td : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (conn : Derivation ℚ K K → Matrix I I K)
    (arc : ∀ a, Compatible deg (H a) (derivative (R := K)) 0)
    (coeff : ∀ a D, Compatible deg (H a) (coeffDeriv D) ((conn D).map C))
    (e : I → K) (W : ℕ → (I → K) → Prop)
    (empty : ∀ k, W k 0) (hit : W 0 e)
    (step : ∀ k v, W k v → ∀ D, W (k+1) (covDeriv D (conn D) v))
    (J : Submodule ℂ (I → ℂ))
    (finish : ∀ k, k ≤ m → ∀ v, W k v → (algebraMap K ℂ ∘ v) ∈ J) :
    FiniteTests m H deg (C ∘ e) (· ∈ J) := by
  classical
  obtain ⟨s,basis⟩ := exists_isTranscendenceBasis ℚ K
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp (basis.cardinalMk_eq_trdeg.trans_lt td)
  choose Ds hD using fun i : s =>
    Fields.exists_derivation basis.1 (fun j => if i = j then (1:K) else 0)
  let D : Option s → Derivation ℚ K⟦X⟧ K⟦X⟧
    | none => (derivative (R := K)).restrictScalars ℚ
    | some i => coeffDeriv (Ds i)
  let M : Option s → Matrix I I K⟦X⟧
    | none => 0
    | some i => (conn (Ds i)).map C
  have delta (i j) : D i (coord Subtype.val j) = if i = j then 1 else 0 := by
    cases i <;> cases j <;>
      simp [D,coord,coeffDeriv_C,coeffDeriv_X,hD,apply_ite C]
  let c : Coords K I s := {
    z := Subtype.val
    basis := basis
    op i := covDeriv (D i) (M i)
    deriv i b := ⟨_,covDeriv_smul _ _ b⟩
    self := by intros; rw [covDeriv_smul,delta,ite_eq_left rfl,one_smul]
    apart := by rintro i j h v; rw [covDeriv_smul,delta,ite_eq_right h,zero_smul,add_zero]
  }
  refine glass.finiteTests prod zero c ?_ _ _ ?_
  · intro a _ _ h i
    have t : Compatible deg (H a) (D i) (M i) := by
      cases i
      · exact arc a
      · exact coeff a _
    exact t.small h
  intro w le
  obtain ⟨v,hv,eq⟩ : ∃ v, W w.length v ∧ c.word w (C ∘ e) = C ∘ v := by
    clear le
    induction w with
    | nil => exact ⟨_,hit,rfl⟩
    | cons i w ih =>
      obtain ⟨v,hv,eq⟩ := ih
      rw [Coords.word, LinearMap.comp_apply,eq]
      cases i with
      | none =>
        refine ⟨_,empty _,?_⟩
        funext
        simp [c,D,M,covDeriv]
      | some i => exact ⟨_,step _ _ hv (Ds i),covDeriv_C ..⟩
  rw [eq]
  convert finish _ le v hv using 1
  funext
  simp [constant,Osculation.lift]

end DetectsScalars

end OAI.NumberTheory.Transcendence.Schanuel.Osculation
