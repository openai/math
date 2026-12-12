module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Packet
import OAI.NumberTheory.Transcendence.Schanuel.Places.Mean
import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Root
import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Specialization

/-!
# Lower bounds for the mass of a packet

Average over conjugates fixing the base to transfer a mass bound for a set of evaluations to the
prescribed packet.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open Orbit PolynomialGap Metric

variable {ι : Type} {m : ℕ}

section Orbit

open Arith.Elim Polynomial

variable {a : Fin m → ℂ} (ha : AlgebraicIndependent ℚ a) {H : ℕ}

include ha

lemma powers {z : ℂ} {k : ℕ} (hk : 0 < k) (hz : SizedRoot a H (z^k)) :
    ∃ s : Finset ℂ, s.card ≤ H * k ∧
      ∀ g : Arch, (∀ i, g (a i) = a i) → g z ∈ s := by
  obtain ⟨P,d,_,n,e⟩ := hz
  let Q := (atTuple a P).comp (X^k)
  have hQ : Q ≠ 0 := by
    intro h
    obtain h|⟨_,h⟩ := comp_eq_zero_iff.mp h
    · exact atTuple_ne ha n h
    exact hk.ne' (by simpa only [natDegree_X_pow, natDegree_C] using congrArg natDegree h)
  refine ⟨Q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans ?_), ?_⟩
  · rw [natDegree_comp, natDegree_X_pow]
    exact Nat.mul_le_mul_right _ ((natDegree_atTuple _ _).trans d)
  intro g hg
  rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot, eval_comp, eval_pow, eval_X,
    eval_atTuple, ← map_pow]
  let h := (g.restrictScalars ℤ).toAlgHom
  have eq : snoc a (g (z^k)) = fun i => h (snoc a (z^k) i) := by
    funext i; cases i
    · rfl
    · exact (hg _).symm
  rw [eq, ← MvPolynomial.comp_aeval, AlgHom.comp_apply,
    show MvPolynomial.aeval (snoc a _) P = 0 from e, map_zero]

lemma representatives [Fintype ι] {z : ι → ℂ} {D : ℕ}
    (hz : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ D ∧ SizedRoot a H (z i ^ k)) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (g : J → Arch),
      Fintype.card J ≤ (H * D)^Fintype.card ι ∧
      (∀ j i, g j (a i) = a i) ∧
      ∀ h : Arch, (∀ i, h (a i) = a i) → ∃ j, ∀ i, g j (z i) = h (z i) := by
  classical
  choose k pos le root using hz
  choose s bound mem using fun i => powers ha (pos i) (root i)
  let G := {g : Arch // ∀ i, g (a i) = a i}
  have : Nonempty G := ⟨1,fun _ => rfl⟩
  let f (g : G) (i) : s i := ⟨_,mem i g g.property⟩
  refine ⟨_, inferInstance, Nonempty.map f this, fun j => (Function.invFun f j).val, ?_,
    fun j => (Function.invFun f j).property, fun h hh => ⟨f ⟨h,hh⟩, fun i => ?_⟩⟩
  · rw [Fintype.card_pi, ← Finset.card_univ]
    refine Finset.prod_le_pow_card _ _ _ (fun i _ => ?_)
    rw [Fintype.card_coe]
    exact (bound i).trans (Nat.mul_le_mul_left H (le i))
  · exact congrArg Subtype.val (congrFun (Function.apply_invFun_apply (f := f)) i)

end Orbit

variable {t : Type} [Fintype t] {x : t → ℂ} {idx : Fin m → t}
  {S : Family x idx} {z y : Option ι → t} {n R : ℕ}
  (st : SheetOrbit S z y n R) (d : ℕ)

local notation "a" => (x ∘ idx)
local notation "τ" => 2 * (Real.pi : ℂ) * Complex.I

lemma center (S : Family x idx) (n : ℕ) : a ∈ ball a (S.r n) :=
  mem_ball_self (S.sheet n).radius

def tuple : t ⊕ Option ι → ℂ :=
  Sum.elim (S.w n a) (fun i => Complex.exp (st.L a i / 2^d))

lemma root (i) : ∃ k : ℕ, 0 < k ∧ k ≤ 2^d ∧ SizedRoot a (S.H n) (tuple st d i ^ k) := by
  cases i with
  | inl i =>
    exact ⟨1, Nat.one_pos, Nat.one_le_pow _ _ (by decide),
      by rw [pow_one]; exact (S.sheet n).sizedRoot (center S n) i⟩
  | inr i =>
    refine ⟨_, pow_pos (by decide) d, le_rfl, ?_⟩
    simp only [tuple, Sum.elim_inr, ← Complex.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀ _ (pow_ne_zero d (by norm_num : (2:ℂ) ≠ 0)), st.exponential (center S n)]
    exact (S.sheet n).sizedRoot (center S n) _

lemma at_center (i) : S.w n a (idx i) = a i :=
  congrFun ((S.sheet n).base _ (center S n)) i

lemma cylinder (u) {σ θ : Arch} (e : ∀ i, σ (tuple st d i) = θ (tuple st d i))
    (hσ : σ ∈ packet st d u) : θ ∈ packet st d u := by
  have ew i : σ (S.w n a i) = θ (S.w n a i) := e (.inl i)
  have eq : θ ∘ a = σ ∘ a := by
    funext i
    change θ (a i) = σ (a i)
    rw [← at_center (S := S) (n := n), ew]
  refine ⟨eq.symm ▸ hσ.1, fun i => by rw [← ew, eq]; exact hσ.2.1 i, fun i => ?_⟩
  rw [eq, ← hσ.2.2 i]
  have split (k : ℤ) :
      Complex.exp ((st.L a i + τ * (k:ℂ)) / 2^d) =
        tuple st d (.inr i) * tuple st d (.inr none) ^ k := by
    simp only [tuple, Sum.elim_inr, st.period (center S n), add_div, Complex.exp_add,
      ← Complex.exp_int_mul, div_mul_eq_mul_div, mul_comm (k:ℂ)]
  rw [split, map_mul, map_mul, map_zpow₀, map_zpow₀, e, e]

lemma lift [Fintype ι] (u) (σ : Arch) (hσ : (σ ∘ a) ∈ ball a (S.r n)) :
    ∃ g : Arch, (∀ i, g (a i) = a i) ∧ σ * g ∈ packet st d u := by
  obtain ⟨h,hw,he⟩ := st.loop u d
  obtain ⟨f,fw,fe⟩ := st.transport d hσ (S.indep.map' (f := σ.toAlgHom) σ.toAlgHom.injective)
  have w i : (f * h) (S.w n a i) = S.w n (σ ∘ a) i := by
    rw [AlgEquiv.mul_apply, hw, fw]
  have e : (f * h) ∘ a = σ ∘ a := by
    funext i
    change (f * h) (a i) = _
    rw [← at_center (S := S) (n := n), w]
    exact congrFun ((S.sheet n).base _ hσ) i
  refine ⟨σ⁻¹ * (f * h), fun i => ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, show (f * h) (a i) = σ (a i) from congrFun e i]
    simp
  rw [mul_inv_cancel_left]
  exact ⟨e.symm ▸ hσ, fun i => by rw [e,w],
    fun i => by rw [e, AlgEquiv.mul_apply, he, fe]⟩

-- Spread over all conjugates of the tuple. The estimate uses only
-- their number; polynomial in the two indicated parameters.
lemma spread [Fintype ι] {C p : ℝ}
    (W : Window a (ball a (S.r n)) C p) {k : ℕ}
    (hk : Fintype.card (t ⊕ Option ι) ≤ k) :
    ∃ μ : Law, Supports μ a C ∧
      ∀ u, p / (2 * S.H n * (2:ℝ)^d)^k ≤ μ.mass (packet st d u) := by
  obtain ⟨J,_,_,g,b,hg,rep⟩ := representatives S.indep (root st d)
  obtain ⟨μ,hs,mass⟩ := W.spread g hg
  refine ⟨μ, hs, fun u => le_trans ?_ (mass (packet st d u) ?_)⟩
  · refine div_le_div_of_nonneg_left W.frac.1 (Nat.cast_pos.mpr Fintype.card_pos) ?_
    have H := S.hH n
    exact_mod_cast b.trans ((Nat.pow_le_pow_right (by positivity) hk).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)) k))
  · intro σ hσ
    obtain ⟨h,fix,mem⟩ := lift st d u σ hσ
    obtain ⟨j,hj⟩ := rep h fix
    exact ⟨j,cylinder st d u (fun i => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hj]) mem⟩

public theorem PacketBound.of_estimates : PacketBound := by
  constructor
  intro good hg ι t _ _ x m idx S z y
  obtain ⟨C,hC,win⟩ := Window.of_family S
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1 + (m + 1 + C)) (by norm_num : (1:ℝ) < 2)
  let k := max (l+1) (Fintype.card (t ⊕ Option ι))
  have lk : l+1 ≤ k := le_max_left ..
  refine ⟨k, by omega, fun n R st d => ?_⟩
  obtain ⟨W⟩ := win n
  obtain ⟨μ,supp,mass⟩ := spread st d W (k := k) (le_max_right ..)
  obtain ⟨ν,hν,eq,pres⟩ := hg μ
  refine ⟨ν,hν,fun i => ?_, fun u => ?_⟩
  · rw [eq]
    refine (Box.height supp hC S.indep ((S.sheet n).sizedRoot (center S n) i)).trans ?_
    have h : 1 ≤ (S.H n : ℝ) := by exact_mod_cast S.hH n
    calc
      _ ≤ (1 + (m + 1 + C)) * S.H n := by rw [add_mul 1, one_mul]; gcongr
      _ ≤ (2:ℝ)^l * S.H n := by gcongr
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        · norm_num
        · omega
        · exact le_self_pow₀ h (by omega)
  · refine (mass u).trans_eq (pres _ _ (Set.finite_range (tuple st d)) ?_).symm
    exact fun _ _ e => cylinder st d u (fun i => e _ (Set.mem_range_self i))

end OAI.NumberTheory.Transcendence.Schanuel.Places
