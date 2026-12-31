module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Counter

/-!
# Two-sided focusing of raw sales
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cameras

open Filter _root_.Topology Almanac

variable {I : Type} {L : I → Type}

def Focus (c : Cameras L) (U : UFrame I) (k : c.Target) (p : ∀ i, L i) : Prop :=
  Tendsto (fun i => rdist ((c i).feed.pull (k i)) ((c i).plate (p i))) U.f (𝓝 0)

variable {c : Cameras L} {U : UFrame I} {k : c.Target} {p : ∀ i, L i}

lemma Focus.miss (h : c.Focus U k p) : Tendsto (fun i => (c i).miss (k i) (p i)) U.f (𝓝 0) :=
  squeeze_zero (fun i => (c i).miss_nn ..) (fun _ => gap_le_rdist ..) h

variable [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]
  {T : Tariff U L} {m : ℝ}

lemma Focus.inf {k' : c.Target} {q : ∀ i, L i}
    (h : c.Focus U k p) (h' : c.Focus U k' q) (good : ∀ᶠ i in U.f, (c i).Good) :
    c.Focus U (k ⊓ k') (p ⊔ q) := by
  have z := Tendsto.add h h'
  rw [zero_add] at z
  refine squeeze_zero' (.of_forall fun _ => rdist_nonneg ..) ?_ z
  filter_upwards [good] with i g
  simp only [Pi.inf_apply,Pi.sup_apply,g.dark,Mor.pull_inf]
  exact le_trans (le_add_of_nonneg_left (rdist_nonneg ..)) (rdist_sup_add_rdist_inf ..)

lemma Focus.market {A : Type*} {p : A → ∀ i, L i} {b : A → c.Target}
    (good : ∀ᶠ i in U.f, (c i).Good) (s : Finset A)
    (h : ∀ d ∈ s, c.Focus U (b d) (p d)) :
    c.Focus U (s.inf b) (s.sup p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty,Finset.sup_empty]
    refine tendsto_const_nhds.congr' (good.mono fun i g => ?_)
    change 0 = rdist ((c i).feed.pull ⊤) ((c i).plate ⊥)
    rw [g.white,Mor.pull_top,rdist_self]
  | insert d s _ ih =>
    rw [Finset.inf_insert,Finset.sup_insert]
    exact (h d (Finset.mem_insert_self ..)).inf
      (ih fun _ e => h _ (Finset.mem_insert_of_mem e)) good

lemma Focus.zoom (h : c.Focus U k p) (good : ∀ᶠ i in U.f, (c i).Good) {r : ℝ}
    (price : Tendsto (fun i => gap ⊤ (k i)) U.f (𝓝 r)) :
    Tendsto (fun i => rk (p i) * (c i).zoom) U.f (𝓝 r) := by
  have z := (((h.miss.const_mul 2).add price).sub h)
  rw [mul_zero,zero_add,sub_zero] at z
  refine z.congr' (good.mono fun i g => ?_)
  rw [pull_metric g.epic,g.price]
  unfold Camera.miss
  ring

lemma Focus.price (h : c.Focus U k p) (w : c.Well T m)
    {r : ℝ} (price : Tendsto (fun i => gap ⊤ (k i)) U.f (𝓝 r))
    {v} (sale : Tendsto (fun i => rk (p i) / T.fee i) U.f (𝓝 v)) :
    r = v * m :=
  tendsto_nhds_unique (h.zoom w.good price) (w.scale sale)

lemma Focus.sale (h : c.Focus U k p) (w : c.Well T m) (pos : 0 < m)
    {r : ℝ} (price : Tendsto (fun i => gap ⊤ (k i)) U.f (𝓝 r)) :
    Tendsto (fun i => rk (p i) / T.fee i) U.f (𝓝 (r / m)) := by
  refine ((h.zoom w.good price).div w.scalar pos.ne').congr' ?_
  filter_upwards [w.scalar.eventually (lt_mem_nhds pos)] with i pi
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul pi.ne')

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cameras

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Anchor Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  [GenericKit.{0}] [Serre.Available.{0}] {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
  {I : Type} {U : UFrame I} {T : I → Terrain l (fun _ => a)}
  {z : Actual s o I} {W : I → ℝ} {x y : I → Sigils}

/-- A year-width film whose invoice slices are in focus. -/
structure Radar (P : Placard o b T (z.parcels x y)) (f : z.Films W) (m : ℝ)
    (K : b.Invoice (venues T) → (z.table U).Result)
    (ok : b.Invoice (venues T) → Prop) : Prop where
  primed : f.Primed U T m
  tuned (d : b.Invoice (venues T)) : ok d →
    ∃ v : z.Domain, (z.table U).vote v = K d ∧
      Cameras.Focus f.cameras U v (P.saleW W d.plaint)

namespace Radar

variable {P : Placard o b T (z.parcels x y)} {f : z.Films W} {m : ℝ}
  {K : b.Invoice (venues T) → (z.table U).Result}

section
variable {ok : b.Invoice (venues T) → Prop} (h : Radar P f m K ok)
include h

lemma price {D : Type*} (d : D → b.Invoice (venues T)) (t : Finset D)
    (valid : ∀ i ∈ t, ok (d i)) :
    ∃ v : z.Domain,
      Tendsto (fun i => gap ⊤ (v i)) U.f (𝓝 (gap ⊤ (t.inf fun i => K (d i)))) ∧
      Cameras.Focus f.cameras U v (t.sup fun i => P.saleW W (d i).plaint) := by
  choose! p e foc using fun i hi => h.tuned _ (valid i hi)
  refine ⟨t.inf p, ?_, Cameras.Focus.market (h.primed.well x y).good t foc⟩
  have k := (z.table U).price h.primed.rate.ok (t.inf p)
  rwa [(z.table U).infs h.primed.rate.ok, Finset.inf_congr rfl e] at k

lemma sale (pos : 0 < m) {D : Type*} (d : D → b.Invoice (venues T)) (t : Finset D)
    (valid : ∀ i ∈ t, ok (d i)) :
    Tendsto (fun i =>
      rk ((t.sup fun j => P.saleW W (d j).plaint) i) /
        (widthTariff o T (z.parcels x y) U W).fee i)
      U.f (𝓝 (gap ⊤ (t.inf fun i => K (d i)) / m)) := by
  obtain ⟨_,pr,fo⟩ := h.price d t valid
  exact fo.sale (h.primed.well x y) pos pr

end

omit [GenericKit] [Serre.Available] in
lemma gap_len {C : Ac} [Abel C] [Measured C] {V : C} (v : Sb V) :
    gap ⊤ v = len C v.quot := by
  rw [gap,top_inf_eq,Sb.rk_top,Sb.rk_eq,sub_eq_iff_eq_add', Length.sb_add_quot]

variable (h : Radar P f m K (fun d => d.Valid U)) {μ : ℝ} (dep : P.Deploys U μ W)
include h dep

lemma counter : Counter U P W m K where
  nonneg := (h.primed.well x y).nonneg
  quoteCost Ω t good := by
    obtain ⟨_,pr,fo⟩ := h.price id t (fun d hd => (good d hd).toValid)
    rw [← gap_len, mul_comm]
    refine fo.price (h.primed.well x y) pr ?_
    have joins := Tariff.Tracks.finset_sup
      (p := fun d : b.Invoice (venues T) => P.saleW W d.plaint)
      (q := fun d => P.couponW U W d.plaint)
      (s := t)
      (fun d hd => dep.tracks (good d hd))
    simpa [Finset.sup_apply] using joins.tendsto_rk

lemma plays [U.CI] [LengthComplete (z.table U).plan.cat] (qu : Quorum U P W)
    (sp : Mask.Split (P.giftW U W) (budget μ)) :
    f.Plays U P μ m (sweep U K) := by
  have k := h.counter dep
  refine ⟨⟨h.primed,?_,?_⟩,?_⟩
  · intro Ω
    rw [gap_len, k.gross dep qu, mul_comm (budget μ Ω)]
    exact mul_le_mul_of_nonneg_left (sp.bound _) k.nonneg
  · intro Ω d gd
    obtain ⟨t,gt,le⟩ := qu gd
    obtain ⟨v,vote,fo⟩ := h.tuned t gt.toValid
    obtain ⟨w,e⟩ := (z.table U).surjective h.primed.rate.ok (sweep U K Ω)
    have hit : Cameras.Miss f.cameras U w (P.saleW W t.plaint) 0 := by
      have g := (z.table U).merit h.primed.rate.ok w v
      rw [e,vote,gap_eq_zero.mpr (sweep_le gt)] at g
      have e' := g.add fo.miss
      rw [add_zero] at e'
      exact (Cost.of_tendsto e').smaller (.of_forall fun i => (f i).camera.regret ..)
    have hit' := (h.primed.well x y).via hit (dep.tracks gt) (dep.tracks gd)
    rw [gap_eq_zero.mpr le, zero_mul, zero_add] at hit'
    exact ⟨w,e, Cost.tendsto hit' (.of_forall fun i => (f i).camera.miss_nn ..)⟩
  · have : CompleteSpace (z.table U).Resultᵒᵈ := inferInstanceAs (CompleteSpace (z.table U).Result)
    exact fun Ω p => (((k.foot dep qu).split k.nonneg sp).split Ω p).symm

end Radar
end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
