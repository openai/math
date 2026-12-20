/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Swell

public import OAI.NumberTheory.RankCircuits.Assembly.Texture
public import OAI.NumberTheory.RankCircuits.NSA.Slow
public import OAI.NumberTheory.RankCircuits.Assembly.NearFlag

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Pas Collision

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
    {V : C.Obj} {V' : HPrime → H.Obj}

set_option synthInstance.maxSize 4096

lemma nudged_nd {F X : V.Flag} {k : ℝˢ} (h : F.Nudged X k) (p : 0 ≤ k) (m : G.Mod k) :
    F.nd X ≤ G.res k := by
  have t : 0 ≤ G.res k := by rtrop only [p,m]
  cash only [t, h.nd_sq m,h.nd₁ m]

structure Quoin (G : Scale) (cap : ℝˢ) where
  mesh : Grain G
  lo : mesh.lo = -cap
  hi : mesh.hi = cap
  fine : mesh.Fine (G.v)⁻¹

namespace Quoin
variable {cap : ℝˢ}

lemma nonempty (p : 0 ≤ cap) (m : G.Mod cap) : Nonempty (Quoin G cap) :=
  let ⟨s,l,h,f⟩ := Grain.exists_fine G (-cap) cap (G.v)⁻¹ (by trop) (by trop) m.neg m (by trop)
  ⟨⟨s,l,h,f⟩⟩

lemma box (r : Quoin G cap) {F : V.Flag} (h : F.On r.mesh) : F.box cap := by
  simpa only [r.lo,r.hi] using h.within

lemma snap (r : Quoin G cap) [C.Compact] (a : w.Bundle V V') {F : V.Flag} (h : F.box cap) :
    ∃ Z : V.Flag, Z.On r.mesh ∧ Z.Nudged F (G.v)⁻¹ ∧ a.dg F ≤ a.dg Z := by
  have : Legal V' := a.legal_hot
  have b : F.Within r.mesh.lo r.mesh.hi := by rw [r.lo,r.hi]; exact h
  obtain ⟨p,m⟩ := r.mesh.exists_pick_cut F (fun U => -(a.d U))
  obtain ⟨l,u⟩ := b.round_bounds p r.fine (by trop)
  refine ⟨_,F.round_on p,.of_bracket l u,?_⟩
  layer v
  rw [b.cut_round]
  exact sub_le_sub (neg_le_neg_iff.mp (m.snap v)) le_rfl

end Quoin


open Filter

variable {I : NSA.Obj} [Testable I] [Nonempty I.El]
variable {A : I → Type*} {S : NSA.Space} [∀ i, Law (A i) S]

lemma uniform_slack (hg : ⊥ < G)
    {r : I → G.R} (l : Legal r) (h : ∀ i, r i ≤ₐ[2] 0) :
    ∀ᶠ ε in Slow, ∀ i, r i ≤ₐ[G.res ε⁻¹] 0 := by
  obtain ⟨w,b⟩ := l.exists_max
  have h₀ : (max (r w) 0).val ≺ 1 := by rtrop only [hg,h w]
  filter_upwards [slow_lt G hg,slow_tiny' h₀] with ε p e i
  rtrop only [p,e,b i]

lemma uniform_max_slack {U : NSA.RSpace} [∀ i, RLaw (A i) U] (hg : ⊥ < G)
    (a : Stocked A) (r : ∀ i, A i → G.R) (l : Legal r)
    (lr : RewardOn r) (h : ∀ i x, r i x ≤ₐ[2] 0) :
    ∀ᶠ ε in Slow, ∀ i x, r i x ≤ₐ[G.res ε⁻¹] 0 := by
  obtain ⟨w,b,m⟩ := a.max _ lr
  filter_upwards [uniform_slack hg (r:=fun i => r i (w i)) (by legal) (fun i => h i _)]
    with ε k i x
  exact (AlmostLE.of_le (m i x)).trans (k i)


open Cardinal in
instance : Common ℤˢ := ⟨by standardize; exact mk_le_aleph0.trans aleph0_le_continuum⟩

instance : Nonempty ShelfGrid := by
  have h : 0 < horizonN := horizonN_gt 0
  standardize with h
  exact ⟨⟨0,h⟩,⟨0,h⟩⟩

lemma slowIntro {B : NSA.Obj.{0}} [Common B] {P : ℝˢ → B → Prop}
    (h : ∀ f : ShelfGrid ⟶ᵢ B, ∀ᶠ ε in Slow, ∀ i, P ε (f i)) :
    ∀ᶠ ε in Slow, ∀ b, P ε b := by
  apply via_swell
  apply swIntro
  intro f; apply via_slow; simpa using h f

lemma uniform_slack_all {B : NSA.Obj.{0}} [Common B] (hg : ⊥ < G)
    {r : B → G.R} (l : Legal r) (h : ∀ i, r i ≤ₐ[2] 0) :
    ∀ᶠ ε in Slow, ∀ i, r i ≤ₐ[G.res ε⁻¹] 0 := by
  apply slowIntro
  intro f
  exact uniform_slack (r:=fun i => r (f i)) hg (by legal) (fun _ => h _)

private lemma min_slack_point {α : Type*} {r d : α → G.R} {c : G.R} {w : α}
    (cd : 0 ≤ c ∧ c ≼ 1) (dw : 0 ≤ d w)
    (best : ∀ x, r w + c * d w + d w ≤ r x + c * d x + d x)
    (low : 0 ≤ₐ[2] r w + c * d w)
    (h : ∀ δ, 0 < δ → 1 ≼ δ → ∃ x, r x ≤ₐ[2] δ ∧ d x ≤ₐ[2] δ) :
    max (r w) (d w) ≤ₐ[2] 0 := by
  have : r w + c * d w + d w ≤ₐ[2] 0 := by
    set t := r w + c * d w + d w
    by_contra z
    obtain ⟨x,a,b⟩ := h (t/2/(2+c)) (by trop only [z,cd]) (by trop only [z,cd])
    have k := (a.add (b.mul_left_nonneg cd.1 (by trop only [cd]))).add b
    rw [show t/2/(2+c)+c*(t/2/(2+c))+t/2/(2+c) = t/2 by
      have := cd.1
      field_simp
      ring] at k
    trop only [k,best x,z]
  trop only [cd,dw,low,this]

lemma uniform_min_slack {U : NSA.RSpace} [∀ i, RLaw (A i) U]
    (hg : ⊥ < G) (a : Stocked A) (r d : ∀ i, A i → G.R) (c : I → G.R)
    (lr : Legal r) (ld : Legal d)
    (p : PenaltyOn (fun i x => r i x + c i * d i x + d i x))
    (cd : ∀ i, 0 ≤ c i ∧ c i ≼ 1)
    (dn : ∀ i x, 0 ≤ d i x)
    (low : ∀ i x, 0 ≤ₐ[2] r i x + c i * d i x)
    (h : ∀ i δ, 0 < δ → 1 ≼ δ → ∃ x, r i x ≤ₐ[2] δ ∧ d i x ≤ₐ[2] δ) :
    ∀ᶠ ε in Slow, ∀ i, ∃ x, max (r i x) (d i x) ≤ₐ[G.res ε⁻¹] 0 := by
  obtain ⟨w,b,m⟩ := a.min _ p
  filter_upwards [uniform_slack hg (r:=fun i => max (r i (w i)) (d i (w i))) (by legal)
    (fun i => min_slack_point (cd i) (dn ..) (m i) (low i _) (h i))]
    with ε k i
  exact ⟨_,k i⟩
