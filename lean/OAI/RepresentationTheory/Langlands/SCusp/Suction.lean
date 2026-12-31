module

public import OAI.RepresentationTheory.Langlands.SCusp.Opposition
public import OAI.RepresentationTheory.Langlands.SCusp.Vanish
import OAI.NumberTheory.Langlands.SmRep.AvgBasic

/-!
# Finite opposition with a contraction implies Jacquet detection
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] {π : SmRep G}

open Module Opposition

namespace Suction

/-- A group mapping to ambient G and to a quotient Q. -/
structure Port (G H Q : Type) [Group G] [Group H] [Group Q] where
  embed : H →* G
  reduce : H →* Q
  onto : Function.Surjective reduce

namespace Port

variable {H Q : Type} [Group H] [Group Q]
variable (p : Port G H Q)

def base (π : SmRep G) := π.fixed (p.embed '' (p.reduce.ker : Set H))

lemma mem (v : π) : v ∈ p.base π ↔
    ∀ h, p.reduce h = 1 → π.ρ (p.embed h) v = v := by
  constructor
  · exact fun hv h he => hv _ ⟨h,he,rfl⟩
  · rintro hv _ ⟨h,he,rfl⟩; exact hv h he

def baseAction (π : SmRep G) : H →* End ℂ (p.base π) where
  toFun h := (π.ρ (p.embed h)).restrict (by
    intro v hv
    apply (p.mem _).mpr
    intro g hg
    have := (p.mem _).mp hv (h⁻¹*g*h) (by simp [hg])
    rw [← π.ρ_mul, ← map_mul]
    conv => rhs; rw [← this]
    rw [← π.ρ_mul, ← map_mul]
    simp [← mul_assoc])
  map_one' := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    change π.ρ (p.embed 1) _ = v.val
    simp
  map_mul' g h := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    change π.ρ (p.embed _) _ = π.ρ (p.embed g) (π.ρ (p.embed h) _)
    rw [map_mul, π.ρ_mul]

lemma action (π : SmRep G) :
    ∃ σ : Q →* End ℂ (p.base π),
      ∀ h v, (σ (p.reduce h) v).val = π.ρ (p.embed h) v.val := by
  let f (q) := p.baseAction π (p.onto q).choose
  have eq (h) : f (p.reduce h) = p.baseAction π h := by
    let h' := (p.onto (p.reduce h)).choose
    have k : p.baseAction π (h⁻¹*h') = 1 := LinearMap.ext fun v =>
      Subtype.ext ((p.mem _).mp v.property _ (by
        rw [map_mul,map_inv,show p.reduce h' = _ from (p.onto _).choose_spec, inv_mul_cancel]))
    change p.baseAction π h' = _
    calc
      _ = p.baseAction π h * p.baseAction π (h⁻¹*h') := by rw [← map_mul,mul_inv_cancel_left]
      _ = _ := by rw [k,mul_one]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, ?_⟩
  · rw [← map_one p.reduce, eq, map_one]
  · intro x y
    change f _ = f _ * f _
    obtain ⟨g,rfl⟩ := p.onto x
    obtain ⟨h,rfl⟩ := p.onto y
    rw [← map_mul,eq,eq,eq,map_mul]
  · intro h v
    change (f _ v).val = _
    rw [eq]; rfl

end Port

variable {H R : Type} [Group H] [Ring R]

def Held (p : Port G H Rˣ) (e f : R) (v : π) : Prop :=
  ∀ h, InRect e f ((p.reduce h).val - 1) → π.ρ (p.embed h) v = v

structure Works (p : Port G H Rˣ) (e f : R) (U N : Subgroup G) (t : G) : Prop where
  regular : Regular R
  cut : Cut e f
  compact : IsCompact (N : Set G)
  sees (u : G) : u ∈ N →
    ∃ h, p.embed h = u ∧ InRect e f ((p.reduce h).val - 1)
  lifts (x : R) : InRect e f x →
    ∃ h, p.embed h ∈ N ∧ (p.reduce h).val - 1 = x
  contracts (u : G) : u ∈ U →
    ∀ᶠ m : ℕ in atTop, t^m * u * (t^m)⁻¹ ∈ N
  stable (u : G) : u ∈ N → t * u * t⁻¹ ∈ N
  transports (h : H) : InRect f e ((p.reduce h).val - 1) →
    ∃ g, p.embed g = t⁻¹ * p.embed h * t ∧ InRect e f ((p.reduce g).val - 1)

variable {p : Port G H Rˣ} {e f : R} {U N : Subgroup G} {t : G}

namespace Works
variable (k : Works p e f U N t)
include k

lemma held_cube {v : π}
    (hv : v ∈ p.base π) (hn : v ∈ π.fixed (N : Set G)) :
    Held p e f v := by
  intro h hr
  obtain ⟨g, hg, eg⟩ := k.lifts _ hr
  have e : p.reduce g = p.reduce h := Units.ext (sub_left_inj.mp eg)
  rw [← (show g * (g⁻¹*h) = h by group), map_mul, π.ρ_mul,
    (p.mem _).mp hv _ (by rw [map_mul,map_inv,e,inv_mul_cancel]), hn _ hg]

lemma swap {v : π} (hv : Held p e f v) : Held p f e (π.ρ t v) := by
  intro h hr
  obtain ⟨g, eg, hg⟩ := k.transports _ hr
  rw [← π.ρ_mul, show p.embed h * t = t * p.embed g by rw [eg]; group,
    π.ρ_mul, hv g hg]

/-- A nonzero lower-held vector gives an upper-held one by a linear
combination of N-translates. -/
lemma oppose [Finite R] {v : π} (hv : Held p f e v) (hn : v ≠ 0)
    (S : Submodule ℂ π) (hs : ∀ u ∈ N, π.ρ u v ∈ S) :
    ∃ w ∈ S, w ≠ 0 ∧ Held p e f w := by
  obtain ⟨σ, a⟩ := p.action π
  let v' : p.base π := ⟨v, (p.mem _).mpr fun g hg => hv g (by
    rw [hg,Units.val_one,sub_self]
    exact InRect.zero)⟩
  have vl : Holds σ f e v' := by
    intro x hx
    obtain ⟨g,eg⟩ := p.onto (trans x)
    apply Subtype.ext
    rw [act,← eg,a]
    exact hv g (by rw [eg,trans_val (hx.sq k.cut.swap), add_sub_cancel_left]; exact hx)
  let w := avg σ e f v'
  refine ⟨w.val, ?_, ?_, ?_⟩
  · change (p.base π).subtype (avg _ _ _ _) ∈ S
    rw [avg_sum,map_sum]
    refine S.sum_mem fun x _ => ?_
    obtain ⟨g,hg,eg⟩ := k.lifts _ (in_rect x)
    have e : trans x.val = p.reduce g := Units.ext
      (by rw [trans_val ((in_rect _).sq k.cut), ← eg, add_sub_cancel])
    change (σ (trans _) _).val ∈ S
    rw [e,a]
    exact hs _ hg
  · intro hz
    have zv : v' = 0 := inject k.regular k.cut v' vl (Subtype.ext hz)
    exact hn (congrArg Subtype.val zv)
  · intro g hg
    have e := k.cut.holds_avg σ v' hg
    change σ _ w = w at e
    rw [show trans ((p.reduce g).val - 1) = p.reduce g from
      Units.ext (by rw [trans_val (hg.sq k.cut), add_sub_cancel])] at e
    rw [← a, e]

variable [Finite R] [IsTopologicalGroup G]

omit [Finite R] [IsTopologicalGroup G] in
lemma stable_pow (m : ℕ) (u : G) (hu : u ∈ N) :
    t^m * u * (t^m)⁻¹ ∈ N := by
  induction m with
  | zero => simpa
  | succ m ih => simpa [pow_succ',mul_assoc] using k.stable _ ih

private lemma persists (m : ℕ) {v : π} (hv : Held p e f v)
    (hz : π.avg N (π.ρ (t^m) v) = 0) : v = 0 := by
  induction m generalizing v with
  | zero =>
    rw [pow_zero,π.ρ_one] at hz
    rw [π.avg_fixed k.compact] at hz
    · exact hz
    · intro u hu
      obtain ⟨h,rfl,he⟩ := k.sees _ hu
      exact hv _ he
  | succ m ih =>
    by_contra hn
    obtain ⟨w, hw, hne, wh⟩ := k.oppose (k.swap hv)
      (fun z => hn (by simpa using congrArg (π.ρ t⁻¹) z))
      (LinearMap.ker ((π.avg N).comp (π.ρ (t^m)))) (fun u hu => by
        change π.avg N (π.ρ (t^m) _) = 0
        rw [← π.ρ_mul, ← π.ρ_mul, show t^m * u * t = (t^m * u * (t^m)⁻¹)*t^(m+1)
          by rw [pow_succ]; group, π.ρ_mul, π.avg_ρ k.compact (k.stable_pow m _ hu), hz])
    exact hne (ih wh hw)

lemma zero (van : Vanishes π U) {v : π}
    (hv : v ∈ p.base π) (hn : v ∈ π.fixed (N : Set G)) : v = 0 := by
  obtain ⟨m, hm⟩ := (van.eventually_mem (atTop : Filter ℕ)
    (fun m => LinearMap.ker ((π.avg N).comp (π.ρ (t^m)))) (fun g hg w => by
      filter_upwards [k.contracts g hg] with m hu
      change π.avg N (π.ρ _ _) = 0
      rw [map_sub,map_sub, ← π.ρ_mul, ← mul_inv_cancel_right (t^m*g) (t^m)⁻¹,
        inv_inv, π.ρ_mul, π.avg_ρ k.compact hu, sub_self]) v).exists
  exact k.persists m (k.held_cube hv hn) hm

end Works

end Suction
end OAI.RepresentationTheory.Langlands.SCusp
