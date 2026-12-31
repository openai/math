module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.Chorus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pad

import OAI.NumberTheory.Langlands.LatticeModifications.Micro.Giant

/-!
# Axial pricing zone
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum.Chorus

open CategoryTheory.Langlands
open Filter FieldSetup Rates Pin Metric _root_.Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, SemTensor (C i)]
  [∀ i, LocalCore (C i)] [∀ i, TailTensor (C i)]
  {Z : Finset ℕ} {U : UFrame I} {f : Fleet R p}
  {D : ∀ i, Vox R p (C i)}
  {r : Station I l y} {A : Badges} {B : Stand r.v Z} {d : Drum S I} {β : I → ℝ}

variable {h : Chorus U f D r A B d β}

/-- Appender probe setup for one direction and zone. -/
structure Stanza (h : Chorus U f D r A B d β) where
  a : S.clock.Osc
  n : d.Note A
  read : h.X.reading a.1 = n.val
  z : S.Pegboard Z → ℝ
  g : ℝ
  hg : 0 < g
  zone : closedBall z (10*g) ⊆ B.cone
  b : S.clock.Osc → ℝ
  hb (e) : Tendsto (fun i => h.X.base e / β i) U.f (𝓝 (b e))

namespace Stanza

variable (w : Stanza h)

abbrev region := closedBall w.z w.g

lemma region_sub : w.region ⊆ B.cone :=
  (closedBall_subset_closedBall (by linarith [w.hg])).trans w.zone

abbrev fee (ℓ : ℝ) (x : S.Pegboard Z → ℝ) := ℓ * (w.b w.a + x (h.k,w.a))

abbrev slope (ℓ : ℝ) : S.clock.Osc → ℝ := Pi.single w.a ℓ

def lo (i : I) : S.clock.Osc → ℝ :=
  h.X.base + β i • fun e => w.z (h.k,e) - w.g

lemma gap_pos : 0 < 8 * w.g := by linarith [w.hg]


lemma pad (i : I) :
    (y d.slot).Clear h.X.reading p (r.v0.tariff d.slot + β i * (8*w.g)) (w.lo i) :=
  Stand.pad_base h.good w.hg.le (h.pos i) w.zone h.k

lemma lo_nonneg (i e) : 0 ≤ w.lo i e :=
  (add_nonneg ((r.v0.quake d.slot).tariff_nonneg)
    (mul_pos (h.pos i) w.gap_pos).le).trans ((w.pad i).pos e).le

lemma bound : ∃ M > 0, Ticking S.clock M (d.color w.n) ∧
    ∀ᶠ i in U.f, ∀ e, w.lo i e ≤ β i * M := by
  have hb (e) := (w.hb e).add_const (w.z (h.k,e) - w.g)
  let c := clock S.clock (d.color w.n)
  obtain ⟨M,hM⟩ := (Set.finite_range fun e =>
    max (max (c e) (c e)⁻¹) (w.b e + (w.z (h.k,e) - w.g))).bddAbove
  let N := max M 0 + 1
  have hN : 0 < N := by unfold N; positivity
  have hm : M < N := by unfold N; linarith [le_max_left M (0:ℝ)]
  refine ⟨N,hN,fun e => ?_,?_⟩
  · have t := max_le_iff.mp (max_le_iff.mp ((hM (Set.mem_range_self e)).trans hm.le)).1
    have cp : 0 < c e := Real.exp_pos _
    exact ⟨(inv_le_comm₀ hN cp).2 t.2,t.1⟩
  rw [eventually_all]
  intro e
  filter_upwards [(hb e).eventually (gt_mem_nhds
    (lt_of_le_of_lt (max_le_iff.mp (hM (Set.mem_range_self e))).2 hm))]

  intro i hi
  replace hi := mul_le_mul_of_nonneg_left hi.le (h.pos i).le
  rwa [mul_add, mul_div_cancel₀ _ (h.pos i).ne'] at hi

def mini (_w : Stanza h) (i : I) := β i / (d.micro r i).lg

lemma mini_pos (i : I) : 0 < w.mini i := div_pos (h.pos i) (by positivity)

lemma mini_small : Tendsto (fun i => w.mini i / β i) U.f (𝓝 0) := by
  simp_rw [mini, div_right_comm (β _), div_self (h.pos _).ne', one_div]
  exact h.large.lg.inv_tendsto_atTop

lemma seats_mem {x} (hx : x ∈ w.region) {i} (hi : w.mini i ≤ β i * w.g) {v}
    (hv : v ∈ Set.Icc (h.X.base + β i • Function.curry x h.k)
      (h.X.base + β i • Function.curry x h.k + fun _ => w.mini i)) :
    v ∈ seats (w.lo i) (β i * (8*w.g)) := by
  rw [region, mem_closedBall, dist_pi_le_iff w.hg.le] at hx
  constructor
  · exact le_trans (add_le_add_right (smul_le_smul_of_nonneg_left
      (fun e => by
        have hh := hx (h.k,e)
        rw [Real.dist_eq, abs_le] at hh
        change _ ≤ x _
        linarith) (h.pos i).le) _) hv.1
  refine hv.2.trans (fun e => ?_)
  have hh := hx (h.k,e)
  rw [Real.dist_eq, abs_le] at hh
  simp only [lo,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.curry]
  linarith [mul_le_mul_of_nonneg_left hh.2 (h.pos i).le, mul_pos (h.pos i) w.hg]


def loupe (_w : Stanza h) (i : I) (X : ((r.v i).quake d.slot).Loupe h.X.reading) :
    ((r.v i).quake d.slot).Loupe h.X.reading :=
  { X with center := { X.center with label := d.here i }, pre := X.pre, post := X.post }

abbrev reader (i : I) (P : r.poses A i) : ((r.v i).quake d.slot).Pair :=
  { (P.pair ⟨_,w.n.2⟩) with label := d.here i }

lemma grab : ∃ m, ∀ᶠ i in U.f, ∃ X ∈ h.X.root i, (w.loupe i X).center.Tier m := by
  obtain ⟨m,hm⟩ := (h.good h.k).root
  obtain ⟨n,hn⟩ := h.drum.compact
  refine ⟨max m n,?_⟩
  filter_upwards [hm,hn]
  rintro i ⟨X,hX,t⟩ hl
  exact ⟨X,hX,S.levels.subset (le_max_right ..) hl,(t.mono (le_max_left ..)).bound⟩


lemma rung {ℓ} (hℓ : 0 ≤ ℓ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ X ∈ h.X.root i, ∀ H, ∀ x ∈ w.region, ∀ P,
    ⟨i,P⟩ ∈ B.arrived r A h.k β x w.mini →
    Rung (w.loupe i X) (w.lo i) (β i * (8*w.g)) (w.slope ℓ) (d.micro r i) (β i) H
      (w.reader i P) (β i * w.fee ℓ x - β i * ε) (β i * w.fee ℓ x + β i * ε) := by
  have t := ((w.hb w.a).sub_const (w.b w.a)).const_mul ℓ
  rw [sub_self,mul_zero] at t
  have u := w.mini_small.const_mul ℓ
  rw [mul_zero] at u
  have e3 : 0 < ε / 3 := by positivity
  filter_upwards [w.mini_small.eventually (ge_mem_nhds w.hg),
    t.eventually (ball_mem_nhds _ e3), u.eventually (ge_mem_nhds e3),
    h.growing.eventually Micro.giant, h.growing.eventually (Micro.wrap he)] with
    i hi ht hu hm hw X hX H x hx P hp
  obtain ⟨X',hX',v,hv,hpit,hdep⟩ := hp.2 w.n.2
  obtain rfl := Option.mem_unique hX hX'
  have hb := h.pos i
  replace hi := (div_le_iff₀' hb).mp hi
  have fz : fuzz (d.micro r i) (β i) ≤ β i * (ε/3) := by
    growth unfold [fuzz] [hm,hw,hb]

  rw [Real.dist_eq,sub_zero,abs_lt] at ht
  have t₁ := mul_lt_mul_of_pos_left ht.1 hb
  have t₂ := mul_lt_mul_of_pos_left ht.2 hb
  rw [mul_left_comm (β i) ℓ,mul_sub (β i),mul_div_cancel₀ _ hb.ne'] at t₁ t₂
  replace hu := mul_le_mul_of_nonneg_left hu hb.le
  rw [mul_left_comm (β i) ℓ,mul_div_cancel₀ _ hb.ne'] at hu
  have t₃ := mul_le_mul_of_nonneg_left (hv.1 w.a) hℓ
  have t₄ := mul_le_mul_of_nonneg_left (hv.2 w.a) hℓ
  simp only [Pi.add_apply,Pi.smul_apply,Function.curry,smul_eq_mul] at t₃ t₄
  refine .inr ⟨.inl rfl,v,w.seats_mem hx hi hv,hpit,hdep.mem,?_,
    .inr ⟨fun i _ => hdep.upper i,?_⟩⟩ <;>
    rw [slope,single_dotProduct,fee] <;>
    linarith only [fz,t₁,t₂,t₃,t₄,hu,mul_pos hb he]

end Stanza
end OAI.NumberTheory.Langlands.LatticeModifications.Drum.Chorus
