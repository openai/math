module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic
import OAI.NumberTheory.Transcendence.VolumeComparison.OperatorBound

/-!
# Squeezing scalar slopes down to a number field

From a scalar slope for all variables, at each embedding over a big
field, take the inf over extensions of a given place. When the series
descend, so do these estimates. Thus conserve mean and individual
bounds when converting to GrowthBudget on the desired number field.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux Arith
open scoped BigOperators

public noncomputable section

/-- Nonnegative and light. -/
structure Airy (K : Type) [Field K] where
  val : Emb K → ℝ
  nonneg : ∀ v, 0 ≤ val v
  light : Emb.light val

namespace Airy

variable {K L : Type} [Field K] [Field L]

@[expose] section

instance : CoeFun (Airy K) (fun _ => Emb K → ℝ) := ⟨val⟩

def arch (a : ℝ) (ha : 0 ≤ a) : Airy K :=
  ⟨fun v => v.arch a, fun v => v.arch_nonneg ha, Emb.light_arch _⟩

instance : Zero (Airy K) := ⟨⟨fun _ => 0, fun _ => le_rfl, Emb.light_zero⟩⟩

instance : Add (Airy K) where
  add f g := ⟨fun v => f v + g v,
    fun v => add_nonneg (f.nonneg v) (g.nonneg v), f.light.add g.light⟩

def scale (f : Airy K) (a : ℝ) (ha : 0 ≤ a) : Airy K :=
  ⟨fun v => a * f v, fun v => mul_nonneg ha (f.nonneg v), f.light.const_mul a⟩

def joint {ι : Type*} (s : Finset ι) (f : ι → Airy K) : Airy K :=
  ⟨fun v => ∑ i ∈ s, f i v, fun _ => Finset.sum_nonneg (fun _ _ => nonneg _ _),
    Emb.light_sum (fun _ _ => light _)⟩

end

lemma le_joint {ι : Type*} (s : Finset ι) (f : ι → Airy K) (v) {i} (hi : i ∈ s) :
    f i v ≤ joint s f v :=
  Finset.single_le_sum (f := fun i => f i v) (fun _ _ => nonneg _ _) hi

lemma envelope (f : Airy K) :
    ∃ g : Option Nat.Primes → ℝ, (∀ p, 0 ≤ g p) ∧ Summable g ∧ ∀ v, f v ≤ g v.base := by
  obtain ⟨g, h, k⟩ := f.light
  exact ⟨fun p => |g p|, fun _ => abs_nonneg _, h.abs, fun v =>
    (le_abs_self _).trans ((k v).trans (le_abs_self _))⟩

variable (f : Airy L) (φ : K →+* L)

/-- Candidate slopes, over a given place of K. -/
def fares (v : Emb K) : Set ℝ :=
  f.val '' {w | w.base = v.base ∧ (w.comap φ).abv = v.abv}

lemma fare (w) : f w ∈ f.fares φ (w.comap φ) := ⟨w, ⟨rfl, rfl⟩, rfl⟩

lemma floor_fares (v) : 0 ∈ lowerBounds (f.fares φ v) := by
  rintro _ ⟨w, -, rfl⟩
  exact f.nonneg w

variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]

lemma nonempty_fares (v) : (f.fares φ v).Nonempty := by
  obtain ⟨w, rfl⟩ := Emb.comap_surjective φ v
  exact ⟨_, f.fare φ w⟩

omit [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L] in
lemma inf_le (w) : sInf (f.fares φ (w.comap φ)) ≤ f w :=
  csInf_le ⟨_, f.floor_fares ..⟩ (f.fare φ w)

lemma inf_nonneg (v) : 0 ≤ sInf (f.fares φ v) :=
  le_csInf (f.nonempty_fares ..) (fun _ hc => (f.floor_fares φ v) hc)

def press : Airy K :=
  ⟨fun v => sInf (f.fares φ v), f.inf_nonneg φ, by
    obtain ⟨g, -, hg, g'⟩ := f.envelope
    refine ⟨g, hg, fun v => ?_⟩
    rw [abs_of_nonneg (f.inf_nonneg φ v)]
    obtain ⟨w, rfl⟩ := Emb.comap_surjective φ v
    exact (f.inf_le ..).trans (g' w)⟩

lemma press_le (w) : f.press φ (w.comap φ) ≤ f w := f.inf_le φ w

lemma mean_press_le : Emb.mean K (f.press φ).val ≤ Emb.mean L f.val := by
  rw [← Emb.mean_comap φ (f.press φ).light]
  exact Emb.mean_mono ((f.press φ).light.comap φ) f.light (f.press_le φ)

lemma press_eq {v v' : Emb K} (h : v.base = v'.base) (ha : v.abv = v'.abv) :
    f.press φ v = f.press φ v' := by
  simp [press, fares, h, ha]

lemma press_le_abv {p} (σ : K →+* completedAt p) (w : Emb L) (hb : w.base = p)
    (hw : ∀ x, w.abv (φ x) = ‖σ x‖) :
    f.press φ (Emb.ofCompleted p σ) ≤ f w := by
  rw [f.press_eq φ (v' := w.comap φ) hb.symm]
  · exact f.press_le ..
  ext x
  rw [← Emb.norm_cHom, Emb.cHom_ofCompleted, Emb.abv_comap, hw]

lemma press_le_comp {p} (σ : L →+* completedAt p) :
    f.press φ (Emb.ofCompleted p (σ.comp φ)) ≤ f (Emb.ofCompleted p σ) :=
  f.press_le_abv φ _ _ rfl (fun x => by rw [← Emb.norm_cHom, Emb.cHom_ofCompleted]; rfl)

lemma press_eq_norm {p} {σ τ : K →+* completedAt p}
    (h : ∀ x, ‖σ x‖ = ‖τ x‖) :
    f.press φ (Emb.ofCompleted p σ) = f.press φ (Emb.ofCompleted p τ) := by
  refine f.press_eq φ rfl ?_
  ext x
  simp only [← Emb.norm_cHom, Emb.cHom_ofCompleted, h]

lemma total (f : Airy K) :
    HasSum (fun p => 𝔼 σ : K →+* completedAt p, f (Emb.ofCompleted p σ))
      (Emb.mean K f.val) := by
  convert f.light.hasSum using 1
  ext p
  rw [Emb.contribution_apply, Emb.localMean_eq_expect]
  exact Fintype.expect_equiv (Emb.completedEquiv p).symm _ _ (fun _ => rfl)

end Airy

variable {K L J X Y : Type} [Field K] [Field L] [Fintype J] [Fintype X] [Fintype Y]
  {e : J → ℕ+} {m : J → ℤ} {p : Option Nat.Primes} {σ : K →+* completedAt p} {b : ℝ}
  (φ : K →+* L) {M : Matrix X Y (Puiseux J K)}

lemma descent {h : J → ℝ} (τ : L →+* completedAt p)
    (ht : ∀ x, ‖σ x‖ = ‖τ (φ x)‖)
    (H : Quote e p τ h m b (M.map (up φ))) :
    Quote e p σ h m b M := by
  constructor
  · refine fun i hi => H.pole i ?_
    rw [coeffM_map_up, ← Matrix.map_zero φ (map_zero φ)]
    exact (Matrix.map_injective φ.injective).ne hi
  · have eq : fiberCost e m p τ h (M.map (up φ)) = fiberCost e m p σ h M := by
      ext i
      rw [fiberCost, fiberCost, opNorm_place _ _ (τ := τ.comp φ) ht]
      rfl
    exact ⟨eq ▸ H.bulk.single, eq ▸ H.bulk.range⟩

/-- Scalar slopes form a closed set. -/
lemma close_quote {s : Set ℝ} {x : ℝ}
    (H : ∀ y ∈ s, Quote e p σ (fun _ => y) m b M)
    (hx : x ∈ closure s) :
    Quote e p σ (fun _ => x) m b M := by
  obtain ⟨w, hw⟩ : s.Nonempty := by
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.mp h] at hx
  have ct (i) :
      Continuous (fun y => fiberCost e m p σ (fun _ => y) M i) := by
    unfold fiberCost depth
    fun_prop
  refine ⟨(H w hw).pole, fun i => ?_, fun hp t => ?_⟩
  · exact le_on_closure (fun y hy => (H y hy).bulk.single i)
      (ct i).continuousOn continuousOn_const hx
  · exact le_on_closure (fun y hy => (H y hy).bulk.range hp t)
      (continuous_finsetSum _ (fun _ _ => ct _)).continuousOn continuousOn_const hx

/-- Descend with the infimal scalar slope. -/
lemma press_quote [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L] (f : Airy L)
    {P : Matrix X Y (Puiseux J L)} (ok : OnM φ P)
    (H : ∀ v : Emb L, v.base = p → Quote e v.base v.cHom (fun _ => f v) m b P) :
    Quote e p σ (fun _ => f.press φ (Emb.ofCompleted p σ)) m b (downM φ P) := by
  refine close_quote ?_ (csInf_mem_closure (f.nonempty_fares φ (Emb.ofCompleted p σ))
    ⟨_, f.floor_fares φ _⟩)
  rintro _ ⟨w, ⟨bw, aw⟩, rfl⟩
  change w.base = p at bw
  subst p
  refine descent φ w.cHom (fun x => ?_) ?_
  · rw [Emb.norm_cHom, ← Emb.abv_comap, aw, ← Emb.norm_cHom, Emb.cHom_ofCompleted]
  · rw [ok]
    exact H w rfl

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
