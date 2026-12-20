module

public import OAI.NumberTheory.ShaAV.Mark.Generic
public import OAI.NumberTheory.ShaAV.Mark.PacketArith
public import OAI.NumberTheory.ShaAV.Mark.JetAnalytic
public import OAI.NumberTheory.ShaAV.Mark.Transverse
import OAI.NumberTheory.ShaAV.Mark.Linear

/-!
## Quantitative transversality away from marked disks

The `Outer` property of a tuple of sections gives transversality and
separation away from the marked disks. It persists under small
perturbations. It can be realized with prescribed integral packets at the
marks; see `Setup.outer`.

### Idea

After packet constraints are imposed it may be difficult to find and
control a discriminant for residual transversality. Instead we use the
discriminant for transversality of the *whole* intersection, in a basis of
deformations that includes tiny deformations breaking the packet
constraints. See `Mark.avoid`. Away from the marked disks this yields
robust control on first jets. This also means we don't need to spread out
the intersection or construct a residual discriminant in positive
characteristic.
-/

@[expose] public section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries

variable [NNData] {p : Nat.Primes} {e : Pad p} {ι : Type}

local notation "w" => World.fin e

/-- Sharpness at every point off the marked disks. -/
def Outer (X : AV) (e : Pad p) (L : ℕ) (z : ι → X) (t : Fin X.g → X → ℂ) : Prop :=
  ∀ x, (∀ a, 1 ≤ X.chord (.fin e) (z a) x) →
    ∀ j, X.Peak (.fin e) x j → Sharp (.fin e) (fun i => jet X x j L (t i))

variable {X : AV} [X.Standard] [X.Algebraic] [MetricKit]
variable {L : ℕ} {z : ι → X}

lemma Outer.perturb {t f : Fin X.g → X → ℂ} (h : Outer X e L z t)
    (g : Good X e) (ht : ∀ i, t i ∈ X.forms L) (hf : ∀ i, f i ∈ X.forms L)
    {B} (hB : B < 1) (hb : ∀ i x, X.fee 1 L w (f i - t i) x ≤ B) :
    Outer X e L z f := by
  intro x hx j hj
  apply (h x hx j hj).perturb hB
  intro i d
  rw [← jet_sub hj.ne (hf i) (ht i)]
  exact jet_coeff_le g.disc g.slack hj ((X.forms L).sub_mem (hf i) (ht i)) (hb i) d

variable [SmoothKit]

lemma Outer.simple {f : Fin X.g → X → ℂ} (h : Outer X e L z f)
    (g : Good X e) (hf : ∀ i, f i ∈ X.forms L)
    (hb : ∀ i x, X.fee 1 L w (f i) x ≤ 1)
    {x} (hx : ∀ a, 1 ≤ X.chord w (z a) x) (hx' : x ∈ zeros f) :
    X.TransverseAt x L f ∧ ∀ y ∈ zeros f, X.chord w y x < 1 → y = x := by
  obtain ⟨j,hj⟩ := X.exists_peak w x
  have hz i : constantCoeff (jet X x j L (f i)) = 0 := by rw [jet_const, hx' i, zero_div]
  have sharp := h x hx j hj
  refine ⟨(jet_transverse_iff hf hj.ne hx').mpr (sharp.injective hz), ?_⟩
  intro y hy hy'
  obtain ⟨t,ht,rfl⟩ := g.disc.add_surj (x := x) (y := y) (by simpa)
  have : t = 0 := by
    apply sharp.isolated hz (fun i => jet_coeff_le g.disc g.slack hj (hf i) (hb i)) ht
    intro i
    simpa only [localFn, hy i, zero_div] using
      jet_hasSeries g.disc hj (hf i) t (fun j => ((w).le_sup t j).trans_lt ht)
  rw [this, g.disc.zero, add_zero]

private noncomputable def ccLM {σ : Type} : MvPowerSeries σ ℂ →ₗ[ℂ] ℂ where
  toFun := constantCoeff
  map_add' := map_add _
  map_smul' := by simp

lemma Setup.outer [PacketKit] [Fintype ι] {K : Amb} {m : ℕ} {k : ι → X.ι}
    (S : Setup X e K m L z k) (hArc : (X.param.arc 0).Rat K) (hRob : Robust X L e)
    (b : Fin X.g → ι → MvPowerSeries (Fin X.g) ℂ)
    (hb : ∀ i a d, coeff d (b i a) ∈ K) (hi : ∀ i a d, (w).v (coeff d (b i a)) ≤ 1) :
    ∃ t : Fin X.g → X → ℂ,
      (∀ i, t i ∈ X.forms L) ∧ (∀ i, Covariant X.act K (t i)) ∧
      (∀ i x, X.fee 1 L w (t i) x ≤ 1) ∧
      (∀ i a d, Finsupp.weight X.wt d ≤ m * X.e →
        coeff d (jet X (z a) (k a) L (t i)) = coeff d (b i a)) ∧
      Outer X e L z t := by
  let bad := fun r : Fin X.g → Row X L => ¬ X.Transverse L (fun i => (rowForm X L (r i)).val)
  obtain ⟨t,hsmall,hfix,hsolve,havoid⟩ :=
    avoid (w).v Mist.Ultra.na S.system (fun i => packet X m (b i))
      bad {g | Fixes g K}
      p.val (by rw [World.v_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt))
      (by exact_mod_cast p.property.ne_zero)
      (fun i => S.solve (hi i))
      (fun _ hg i _ => S.galois hArc (hb i) hg) (by
        intro r T hT
        obtain ⟨c,hc,hfix,h⟩ := hRob r T hT
        exact ⟨c,hc, fun g _ => hfix g, fun _ hc' => not_not.mpr (h _ hc')⟩)
  refine ⟨fun i => (rowForm X L (t i)).val, fun i => (rowForm X L (t i)).property,
    fun i => rowForm_cov S.defined fun g hg => hfix g hg i,
    fun i => rowForm_fee S.good.slack (hsmall i),
    fun i => S.system_eq.mp (hsolve i), ?_⟩

  intro x hx j hj h hh
  let J := (jetLM hj.ne L).comp (rowForm X L)
  apply havoid (ccLM.comp J) ((slope h).comp J)
  · intro r hr
    exact first_le hh (jet_coeff_le S.good.disc S.good.slack hj
      (rowForm X L r).property (rowForm_fee S.good.slack hr))
  · exact S.controls hx hj hh (by simp) (by simp)
  · exact S.controls hx hj hh (by simp) (by simp)
  intro r hr htrans
  have hx' : x ∈ zeros (fun i => (rowForm X L (r i)).val) := by
    intro i
    have hi : constantCoeff (jet X x j L (rowForm X L (r i)).val) = 0 := (hr i).1
    simpa [jet_const,hj.ne] using hi
  have hz := (jet_transverse_iff (fun i => (rowForm X L (r i)).property) hj.ne hx').mp
    (htrans x hx') h (fun i => (hr i).2)
  simp [hz] at hh

end SAV.Mark
