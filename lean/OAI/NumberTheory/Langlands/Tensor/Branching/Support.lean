module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Reservoir.Crude
public import OAI.NumberTheory.Langlands.Tensor.Price.Topology
public import OAI.NumberTheory.Langlands.Tensor.TensorChange
import OAI.NumberTheory.Langlands.Tensor.TopologyCompact
import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-!
# Support of the envelope

Some supporting price reaches the stabilized envelope at any test.
In conic geometry one can demand homogeneity without lowering any values.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Filter Set Price

variable {X Y K : Type} [Field K]

public theorem along_relabel (q : Price Y K) (f : X → Y) (x) :
    q.along f x = q (Test.relabel f x) := by
  induction x using Test.ind with | _ A t =>
  rw [Test.relabel_mk]; exact q.along_eval ..

public theorem homogeneous_relabel [SMul ℝ X] {q : Price X K} :
    q.Homogeneous ↔ ∀ t : ℝ, 0 < t → ∀ x, q (Test.relabel (t • ·) x) = ↑t * q x := by
  constructor
  · intro h t ht x
    rw [←along_relabel q,h t ht]; rfl
  · intro h t ht
    funext x; rw [along_relabel,h _ ht]; rfl

public theorem continuous_price (x : Test X K) : Continuous (fun q : Price X K => q x) := by
  induction x using Test.ind with | _ A t => exact continuous_eval A t

public theorem isClosed_homogeneous [SMul ℝ X] :
    IsClosed {q : Price X K | q.Homogeneous} := by
  simp only [homogeneous_relabel,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun ht => isClosed_iInter fun x =>
    isClosed_eq (continuous_price _) ((continuous_const_mul_price ht.le).comp (continuous_price x))

namespace Reservoir

variable {a : Atlas X} {τ : Tariff K} (s : Reservoir a τ)

/-- Supports the envelope (stronger than just a pointwise minorant). -/
public structure Supports (q : Price X K) : Prop where
  law : q.Law τ
  inherits : q.Inherits s.env

public theorem Supports.le {s : Reservoir a τ} {q} (h : s.Supports q) : q ≤ s.env :=
  h.inherits.le h.law.one s.subadd

public theorem compact : IsCompact {q | s.Supports q} := by
  refine compact_of_bounded ?_ (fun t => ⟨_,fun _ h => Supports.le h t⟩)
  have e : {q | s.Supports q} = {q : Price X K | q.Law τ} ∩ {q | q.Inherits s.env} :=
    Set.ext (fun _ => ⟨fun h => ⟨h.law,h.inherits⟩,fun h => ⟨h.1,h.2⟩⟩)
  rw [e]
  apply (isClosed_law _ _).inter
  simp only [Inherits,Increase,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_price _) ((continuous_price _).add continuous_const)

/-- Pregiven upper estimates reading the value here via power tests. -/
@[expose] public def Attains (q : Price X K) (x : Test X K) : Prop :=
  ∀ r : ℝ, q x < ↑r → ∀ᶠ n : ℕ in atTop, s.Rate (x^n) (n*r)

public theorem attain [Nonempty X] [GaugeAPI] (x) :
    ∃ q, s.Supports q ∧ s.Attains q x := by
  obtain ⟨q,hq,-,hi,h⟩ := s.gauge.attain x
  refine ⟨q,⟨hq.law_of_nonarch s.na,hi⟩, fun r hr => ?_⟩
  obtain ⟨n,hn⟩ := h r hr
  exact eventually_atTop.mpr ⟨n,fun _ hm => s.rate_of_lt (hn _ hm)⟩


section Cone

variable [SMul ℝ X] {s : Reservoir a (Tariff.trivial (K:=K))}

/-- Supporting prices have the expansion monotonicity needed for
homogenization. -/
public structure Conic (s : Reservoir a (Tariff.trivial (K:=K))) : Prop where
  inv : ∀ {t : ℝ}, 0 < t → ∀ x : X, t⁻¹ • t • x = x
  hom : s.env.Homogeneous
  radial : ∀ q, s.Supports q → ∀ t : ℝ, 1 ≤ t → q.scale t ≤ q.along (t • ·)

public theorem relabel_inv (hi : ∀ {t : ℝ}, 0 < t → ∀ x : X, t⁻¹ • t • x = x)
    {t : ℝ} (ht : 0 < t) (x : Test X K) :
    Test.relabel (t • ·) (Test.relabel (t⁻¹ • ·) x) = x := by
  have e : (t • ·) ∘ (t⁻¹ • ·) = (id : X → X) := by
    funext y
    simpa using hi (inv_pos.mpr ht) y
  rw [Test.relabel_relabel,e,Test.relabel_id]


private theorem zoom {q} (hq : s.Supports q) (hs : s.Conic) {t : ℝ} (ht : 0 < t) :
    s.Supports ((q.along (t • ·)).scale t⁻¹) := by
  refine ⟨(hq.law.along _).scale_trivial (inv_pos.mpr ht),?_⟩
  intro x y b h
  let R := Test.relabel (K:=K) (fun x : X => t • x)
  have hin : s.env.Increase (R x) (R y) (↑t*b) := by
    intro z
    obtain ⟨w,rfl⟩ : ∃ w, R w = z := ⟨_, relabel_inv hs.inv ht z⟩
    have he u : s.env (R u) = ↑t * s.env u := homogeneous_relabel.mp hs.hom t ht _
    rw [←map_mul,←map_mul,he,he,←coe_mul_add]
    exact mul_le_mul_of_nonneg_left (h w) (WithBot.coe_le_coe.mpr ht.le)
  intro z
  have k := mul_le_mul_of_nonneg_left (hq.inherits hin (R z))
    (WithBot.coe_le_coe.mpr (inv_pos.mpr ht).le)
  rw [←map_mul,←map_mul,coe_mul_add, inv_mul_price ht.ne'] at k
  rw [scale,scale]
  simp only [along_relabel]
  exact k

omit [SMul ℝ X] in
private theorem max_exists {q} (hq : s.Supports q) :
    ∃ r, q ≤ r ∧ Maximal s.Supports r := by
  let A := {q | s.Supports q}
  refine zorn_le_nonempty₀ A ?_ q hq
  intro c sub chain y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  let B (i : c) := A ∩ Set.Ici i.val
  have d : Directed (· ⊇ ·) B := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨k,hk,hi,hj⟩ := chain.directedOn i hi j hj
    exact ⟨⟨k,hk⟩, fun _ h => ⟨h.1, le_trans hi h.2⟩, fun _ h => ⟨h.1, le_trans hj h.2⟩⟩
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B d
    (fun i => ⟨_,sub i.property,le_refl i.val⟩)
    (fun _ => s.compact.inter_right isClosed_Ici)
    (fun _ => s.compact.isClosed.inter isClosed_Ici)
  rw [mem_iInter] at hu
  exact ⟨u,(hu ⟨y,hy⟩).1, fun z hz => (hu ⟨z,hz⟩).2⟩

private theorem max_hom (hs : s.Conic) {q} (hq : Maximal s.Supports q) :
    q.Homogeneous := by
  have big (t : ℝ) (ht : 1 ≤ t) (z) :
      q (Test.relabel (t • ·) z) = ↑t * q z := by
    have hp := zero_lt_one.trans_le ht
    have e : (q.along (t • ·)).scale t⁻¹ = q := by
      refine hq.eq_of_ge (zoom hq.1 hs hp) ?_
      intro x
      have k := mul_le_mul_of_nonneg_left (hs.radial q hq.1 t ht x)
        (WithBot.coe_le_coe.mpr (inv_pos.mpr hp).le)
      rw [scale,inv_mul_price hp.ne'] at k
      exact k
    have k := congrArg (fun r : Price _ _ => ↑t * r z) e
    dsimp only [scale] at k
    rwa [mul_inv_price hp.ne', along_relabel] at k
  apply homogeneous_relabel.mpr
  intro t ht z
  rcases le_total 1 t with h|h
  · exact big _ h z
  · have k := big _ ((one_le_inv₀ ht).mpr h) (Test.relabel (t • ·) z)
    have i := relabel_inv hs.inv (inv_pos.mpr ht) z
    rw [inv_inv] at i
    rw [i] at k
    rw [k,mul_inv_price ht.ne']

public theorem Conic.attain [Nonempty X] [GaugeAPI] (hs : s.Conic) (x) :
    ∃ q, s.Supports q ∧ q.Homogeneous ∧ s.Attains q x := by
  obtain ⟨q,hq,h⟩ := s.attain x
  obtain ⟨r,le,m⟩ := max_exists hq
  exact ⟨r,m.1,max_hom hs m,fun _ hx => h _ ((le _).trans_lt hx)⟩

/-- Homogeneity of the global envelope. -/
public theorem homogeneous
    (hi : ∀ {t : ℝ}, 0 < t → ∀ x : X, t⁻¹ • t • x = x)
    (h : ∀ j q, s.admits j q → ∀ t : ℝ, 0 < t →
      ∃ R : a.Y j → a.Y j,
      (∀ x, (a.f j).page (t • x) = (a.f j).page x) ∧
      (∀ i x, (a.f j).atSite i (t • x) = R ((a.f j).atSite i x)) ∧
      R (a.f j).origin = (a.f j).origin ∧
      q.along R = q.scale t) :
    s.env.Homogeneous := by
  have up (t : ℝ) (ht : 0 < t) (x) :
      s.env (Test.relabel (t • ·) x) ≤ ↑t * s.env x := by
    have scale {r : ℝ} (hr : s.env x < ↑r) :
        s.env (Test.relabel (t • ·) x) ≤ ↑(t*r) := by
      obtain ⟨C,hC,hb⟩ := s.rate_of_lt hr
      apply Rate.env_le
      refine ⟨t*C,mul_nonneg ht.le hC,fun j d q hq => ?_⟩
      obtain ⟨R,hp,hs,ho,he⟩ := h j q hq t ht
      rw [d.twist_relabel _ _ R hp hs ho, ←along_relabel q, he, Price.scale]
      refine (mul_le_mul_of_nonneg_left (hb j d q hq) (WithBot.coe_le_coe.mpr ht.le)).trans ?_
      rw [←WithBot.coe_mul, WithBot.coe_le_coe]
      exact le_of_eq (by ring)
    have v : ↑(t⁻¹) * s.env (Test.relabel (t • ·) x) ≤ s.env x := by
      refine le_of_all (fun r hr => ?_)
      refine (mul_le_mul_of_nonneg_left (scale hr) (WithBot.coe_le_coe.mpr
        (inv_pos.mpr ht).le)).trans ?_
      rw [WithBot.coe_mul,inv_mul_price ht.ne']
    have w := mul_le_mul_of_nonneg_left v (WithBot.coe_le_coe.mpr ht.le)
    rwa [mul_inv_price ht.ne'] at w
  apply homogeneous_relabel.mpr
  intro t ht x
  refine (up t ht x).antisymm ?_
  have k := up _ (inv_pos.mpr ht) (Test.relabel (t • ·) x)
  have i := relabel_inv hi (inv_pos.mpr ht) x
  rw [inv_inv] at i
  rw [i] at k
  refine (mul_le_mul_of_nonneg_left k (WithBot.coe_le_coe.mpr ht.le)).trans ?_
  rw [mul_inv_price ht.ne']

end Cone

end Reservoir
end OAI.NumberTheory.Langlands.Tensor.Branching
