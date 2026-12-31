module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Airborne
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DockLaw.Dock
public import OAI.NumberTheory.Langlands.RankLimit.RelaxExists

/-!
# Flattened prices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

omit [Serre.Available.{0}] in
lemma tendsto_double {A : Type*} [TopologicalSpace A] {f : (Σ _ : I, J) → A}
    {g : I → A} {x : A}
    (hf : ∀ i, Tendsto (fun j => f ⟨i,j⟩) V.f (𝓝 (g i))) (hg : Tendsto g U.f (𝓝 x)) :
    Tendsto f (double U V).f (𝓝 x) := by
  intro s hs
  change ∀ᶠ i in U.f, ∀ᶠ j in V.f, f ⟨i,j⟩ ∈ s
  filter_upwards [hg.eventually (eventually_eventually_nhds.mpr hs)] with i hi
  exact (hf i).eventually hi

namespace Port
variable {X : Clear U R} (a : Port D X)
abbrev Ray := ∀ i, (a.paint i).Cut

def shadow (s : a.Ray) : Sb (amber U R X) :=
  (rawPlan U R).sub _ (fun i => (a.label i).pull (s i))

lemma ray_limit (s : a.Ray) :
    ∃ z ≤ a.d (a.shadow s), Tendsto (fun i => a.score i (s i)) U.f (𝓝 z) := by
  have t : Tendsto (fun i => a.score i (s i)) U.f (𝓝 (limUnder U.f _)) :=
    (U.ultra.map _).le_nhds_lim
  refine ⟨_,?_,t⟩
  rw [← t.limsup_eq]
  exact le_iSup₂_of_le s rfl le_rfl

lemma ray_le (s : a.Ray) {z : EReal} (t : Tendsto (fun i => a.score i (s i)) U.f (𝓝 z)) :
    z ≤ a.d (a.shadow s) := by
  obtain ⟨_,le,r⟩ := a.ray_limit s
  exact (tendsto_nhds_unique t r).trans_le le

end Port

namespace AirOK
variable {X : I → Clear V R} (h : AirOK U X) (a : ∀ i, Port D (X i))

lemma shadow (s : ∀ i, (a i).Ray) :
    h.pivot.limit (fun i => (a i).shadow (s i)) =
      (h.lift a).shadow (fun k => s k.1 k.2) :=
  h.pivot_sub _

lemma price (dock : DockLaw V D) (ha : ∀ i, (a i).Valid) :
    (h.lift a).d = h.pivot.limit.relax (fun i => (a i).d) := by
  funext K
  apply le_antisymm
  · refine iSup₂_le fun s e => ?_
    let t : ∀ i, (a i).Ray := fun i j => s ⟨i,j⟩
    choose z hz l using fun i => (a i).ray_limit (t i)
    have tz : Tendsto z U.f (𝓝 (limUnder U.f z)) := (U.ultra.map _).le_nhds_lim
    have f : Tendsto (fun k => (h.lift a).score k (s k)) (double U V).f
        (𝓝 (limUnder U.f z)) :=
      tendsto_double l tz
    have sx : h.pivot.limit (fun i => (a i).shadow (t i)) = K := (h.shadow a t).trans e
    rw [← sx,f.limsup_eq]
    have td := h.pivot.limit.tendsto_val (fun i => (a i).d) (fun i => (a i).shadow (t i))
    refine LE.le.trans ?_ (h.pivot.limit.le_relax _ _ td)
    exact le_of_tendsto_of_tendsto' tz td (fun i => by simpa using hz i)
  · apply RankLimit.relax_le
    rintro L rfl z tz
    simp only [EReal.coe_one,one_mul] at tz
    choose s e t using fun i => dock.recover (a i) (ha i) (L i)
    have x : h.pivot.limit L = (h.lift a).shadow (fun k => s k.1 k.2) := by
      rw [← funext e]
      exact h.shadow a s
    rw [x]
    exact (h.lift a).ray_le _ (tendsto_double t tz)

lemma fades [U.CI] (dock : DockLaw V D) (ha : ∀ i, (a i).Valid) :
    h.pivot.limit.Relaxes (fun i => (a i).d) (h.lift a).d := by
  rw [h.price a dock ha]
  exact h.pivot.limit.relaxes_relax _

lemma valid (dock : DockLaw V D) (ha : ∀ i, (a i).Valid)
    (top : ∀ i, (a i).d ⊤ = 0)
    (tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∀ K, (a i).d K ≤ ε) :
    (h.lift a).Valid := by
  have sum : Tendsto (fun k => (h.lift a).score k ⊤) (double U V).f (𝓝 0) := by
    apply tendsto_double (g := fun _ => 0) _ tendsto_const_nhds
    intro i
    exact top i ▸ dock.total (a i) (ha i)
  have lim (ε : ℝ) (p : 0 < ε) :
      ∀ᶠ k in (double U V).f, ∀ s, (h.lift a).score k s ≤ ε := by
    change ∀ᶠ i in U.f, ∀ᶠ j in V.f, ∀ s, (a i).score j s ≤ ε
    filter_upwards [tiny _ (half_pos p)] with i hi
    refine V.eventually_forall.mpr fun s => ?_
    obtain ⟨_,le,t⟩ := (a i).ray_limit s
    exact t.eventually (ge_mem_nhds ((le.trans (hi _)).trans_lt
      (EReal.coe_lt_coe_iff.mpr (half_lt_self p))))
  constructor
  · exact tendsto_double (g := fun _ => 0) (fun i => (ha i).graph) tendsto_const_nhds
  · intro ε p
    refine ⟨0, ?_⟩
    simpa only [zero_mul,zero_add] using lim ε p
  · intro ε p
    refine ⟨0, ?_⟩
    have neg : ((-(ε/2) : ℝ) : EReal) < 0 := EReal.coe_neg'.mpr (neg_lt_zero.mpr (half_pos p))
    filter_upwards [lim _ (half_pos p),sum.eventually (le_mem_nhds neg)] with k small total s
    rw [zero_mul,zero_add]
    refine (small s).trans ?_
    rw [show ε/2 = -(ε/2) + ε by ring, EReal.coe_add]
    exact add_le_add_left total _

end AirOK

namespace Airborne

variable {X : I → Clear V R} {Y : Clear (double U V) R}
variable {a : ∀ i, Port D (X i)} {b : Port D Y}
variable {Z : I → Raw V R} {W : Raw (double U V) R}
  (p : Pivot (flatHub U V R.G) Z W)
  (e : ∀ i, IsoA (Z i) (amber V R (X i)))
  (f : IsoA W (amber (double U V) R Y))

lemma fades [U.CI] (h : Airborne a b) (hp : p.e.IsRefl) (he : ∀ i, (e i).IsRefl)
    (hf : f.IsRefl) (dock : DockLaw V D) (ha : ∀ i, (a i).Valid) :
    p.limit.Relaxes (fun i K => (a i).d ((e i).hom.push K)) (fun K => b.d (f.hom.push K)) := by
  obtain ⟨h⟩ := h
  have t := h.fades a dock ha
  constructor
  · intro L
    have eq : f.hom.push (p.limit L) = h.pivot.limit (fun i => (e i).hom.push (L i)) :=
      h.cut_comm p e f hp he hf _
    rw [eq]
    exact t.upper _
  · intro K n
    obtain ⟨S,q,l⟩ := t.attain _ n
    choose L hL using fun i => (e i).sub.surjective (S i)
    obtain rfl : S = fun i => (e i).hom.push (L i) := (funext hL).symm
    exact ⟨L, f.sub.injective ((h.cut_comm p e f hp he hf L).trans q),l⟩

end Airborne

namespace AirOK

variable {X : I → Clear V R} (h : AirOK U X)

lemma price_fades [U.CI] (w : Tree) (c : Col)
    (a : ∀ i, w.pos → Port D (X i)) (b : w.pos → Port D h.fly)
    (eq : ∀ k, h.lift (fun i => a i k) = b k)
    (dock : DockLaw V D)
    (ha : ∀ i, ((wordPort w (a i)).col c).Valid) :
    ((h.pivot.word w).col c).limit.Relaxes
      (fun i => Cabinet.price w c (a i)) (Cabinet.price w c b) := by
  have f : Airborne (fun i => wordPort w (a i)) (wordPort w b) :=
    .word w fun k => eq k ▸ .mk h
  exact (f.col c).fades _ _ _
    (strict_flat_col (strict_flat_word (IsoA.isRefl_refl _) w) c)
    (fun _ => strict_compare ..) (strict_compare ..) dock ha

end AirOK

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
