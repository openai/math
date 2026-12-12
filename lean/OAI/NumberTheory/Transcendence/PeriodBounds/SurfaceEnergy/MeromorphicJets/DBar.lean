module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Cutoffs
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Wirtinger

/-!
# Drawing with ∂̄

Smooth sections and smooth L-valued (0,1)-forms. Local equation
`L.Draw s g x`: s smooth with ∂̄s=g near x.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
open scoped ContDiff ComplexConjugate Manifold
open Analytic.Wirtinger

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ}

/-- Pointwise conjugate differential of a coordinate. -/
def bar (h : S → ℂ) : S → ℂ := fun x => conj (dh h x)

lemma Coord.bar_ne (hh : Coord h x) : bar h x ≠ 0 := by simpa [bar] using hh.dh_ne

/-- ∂̄f, in the preferred pointwise bases. -/
def barr (f : S → ℂ) : S → ℂ := fun x =>
  dm 1 (f ∘ (Tile.here x)) ((Tile.here x).symm x)

omit [IsSurface S] in
lemma read_soft' (c : Tile S) (hx : x ∈ c.target) :
    Soft f x ↔ ContDiffAt ℝ ∞ (f ∘ c) (c.symm x) := by
  rw [← read_soft c (c.map_target hx), c.right_inv hx]

lemma here_diff (hf : Soft f x) :
    DifferentiableAt ℝ (f ∘ Tile.here x) ((Tile.here x).symm x) :=
  ((read_soft' _ (Tile.mem_here x)).mp hf).differentiableAt (by simp)

lemma barr_zero (hf : HolAt f x) : barr f x = 0 :=
  dm_zero ((read_hol' _ (Tile.mem_here x)).mp hf).differentiableAt

lemma barr_congr (h : f =ᶠ[𝓝 x] g) : barr f x = barr g x :=
  have ht := Tile.mem_here x
  have hc := (Tile.here x).continuousAt ((Tile.here x).map_target ht)
  dm_of_eq (h.comp_tendsto (hc.tendsto.trans_eq (by rw [(Tile.here x).right_inv ht])))

lemma barr_add (hf : Soft f x) (hg : Soft g x) : barr (f + g) x = barr f x + barr g x :=
  dm_add (here_diff hf) (here_diff hg)

lemma barr_mul (hf : Soft f x) (hg : Soft g x) :
    barr (f * g) x = f x * barr g x + barr f x * g x := by
  simpa only [Function.comp_apply, (Tile.here x).right_inv (Tile.mem_here x)] using!
    dm_mul (here_diff hf) (here_diff hg)

lemma barr_chain {u : ℂ → ℂ} (hu : DifferentiableAt ℝ u (f x)) (hf : HolAt f x) :
    barr (u ∘ f) x = bar f x * dm 1 u (f x) := by
  have he : (f ∘ Tile.here x) ((Tile.here x).symm x) = f x :=
    congrArg f ((Tile.here x).right_inv (Tile.mem_here x))
  rw [← he] at hu ⊢
  exact dm_chain hu ((read_hol' _ (Tile.mem_here x)).mp hf).differentiableAt

lemma barr_read (c : Tile S) (hz : z ∈ c.source) (hf : Soft f (c z)) :
    barr f (c z) = bar c.symm (c z) * dm 1 (f ∘ c) z := by
  have hx := c.map_source hz
  have hu := ((read_soft' _ hx).mp hf).differentiableAt (by simp)
  have h := barr_chain hu (c.hol_symm hx)
  rw [c.left_inv hz] at h
  exact (barr_congr ((c.eventually_right_inverse hx).mono
    fun _ he => congrArg f he.symm)).trans h

omit [IsSurface S] in
lemma Soft.mul (hf : Soft f x) (hg : Soft g x) : Soft (f * g) x :=
  (contMDiffAt_iff_contDiffAt.mpr
    (contDiffAt_fst.mul contDiffAt_snd)).comp x (hf.prodMk_space hg)

namespace Line

def Smooth (L : Line S) (s : S → ℂ) (x : S) : Prop :=
  Soft (s / L.basis x) x

def D (L : Line S) (s : S → ℂ) : S → ℂ :=
  fun x => barr (s / L.basis x) x * L.basis x x

def Draw (L : Line S) (s a : S → ℂ) (x : S) : Prop :=
  ∀ᶠ y in 𝓝 x, L.Smooth s y ∧ L.D s y = a y

section
omit [IsSurface S]

lemma Smooth.congr (hs : L.Smooth s x) (h : s =ᶠ[𝓝 x] t) : L.Smooth t x :=
  ContMDiffAt.congr_of_eventuallyEq hs (h.symm.div (EventuallyEq.refl ..))

lemma Regular.smooth (hs : L.Regular s x) : L.Smooth s x :=
  soft hs

lemma Smooth.mul (hs : L.Smooth s x) (hf : Soft f x) : L.Smooth (f * s) x := by
  rw [Smooth, mul_div_assoc]
  exact hf.mul hs

lemma Smooth.add (hs : L.Smooth s x) (ht : L.Smooth t x) : L.Smooth (s + t) x := by
  unfold Smooth at *
  simpa only [div_eq_mul_inv, add_mul] using hs.add ht

lemma smooth_sum {ι : Type*} {u : ι → S → ℂ} {d : Finset ι}
    (h : ∀ i ∈ d, L.Smooth (u i) x) : L.Smooth (∑ i ∈ d, u i) x :=
  Finset.sum_induction _ (fun t => L.Smooth t x) (fun _ _ => Smooth.add) regular_zero.smooth h

lemma Smooth.ratio (hs : L.Smooth s x) (he : L.Frame e x) : Soft (s / e) x :=
  (Soft.mul hs (soft ((L.here x).1.ratio he))).congr_of_eventuallyEq <|
    (L.ev_ne x).mono fun _ hy => (div_mul_div_cancel₀ hy).symm

lemma Frame.sm_iff (he : L.Frame e x) : L.Smooth s x ↔ Soft (s / e) x :=
  ⟨(·.ratio he), fun h =>
    (he.1.smooth.mul h).congr (he.ev_ne.mono fun _ hy => div_mul_cancel₀ _ hy)⟩

end

lemma D_congr (h : s =ᶠ[𝓝 x] t) : L.D s x = L.D t x := by
  rw [D, D, barr_congr (h.div (EventuallyEq.refl ..))]

lemma Regular.D (hs : L.Regular s x) : L.D s x = 0 := by
  rw [Line.D, barr_zero hs, zero_mul]

lemma Smooth.D_add (hs : L.Smooth s x) (ht : L.Smooth t x) :
    L.D (s + t) x = L.D s x + L.D t x := by
  have he : (s + t) / L.basis x = s / L.basis x + t / L.basis x := funext fun _ => add_div ..
  rw [D, he, barr_add hs ht, add_mul]; rfl

lemma Smooth.D_mul (hs : L.Smooth s x) (hf : Soft f x) :
    L.D (f * s) x = f x * L.D s x + barr f x * s x := by
  rw [D, D, mul_div_assoc, barr_mul hf hs, add_mul, mul_assoc, mul_assoc, Pi.div_apply,
    div_mul_cancel₀ _ (L.nz x)]

lemma Smooth.D_frame (hs : L.Smooth s x) (he : L.Frame e x) :
    L.D s x = barr (s / e) x * e x := by
  have h : s / e * e =ᶠ[𝓝 x] s := he.ev_ne.mono fun _ hy => div_mul_cancel₀ _ hy
  rw [← D_congr h, he.1.smooth.D_mul (hs.ratio he), he.1.D, mul_zero, zero_add]

namespace Draw

lemma eventually (h : L.Draw s a x) : ∀ᶠ y in 𝓝 x, L.Draw s a y :=
  eventually_eventually_nhds.mpr h

lemma here (h : L.Draw s a x) : L.Smooth s x ∧ L.D s x = a x :=
  (show ∀ᶠ y in 𝓝 x, L.Smooth s y ∧ L.D s y = a y from h).self_of_nhds

lemma congr (h : L.Draw s a x) (hst : s =ᶠ[𝓝 x] t) (hab : a =ᶠ[𝓝 x] b) : L.Draw t b x := by
  filter_upwards [h, hst.eventuallyEq_nhds, hab] using fun _ ⟨hs,hd⟩ he h =>
    ⟨hs.congr he, (D_congr he.symm).trans (hd.trans h)⟩

lemma left (h : L.Draw s a x) (hst : s =ᶠ[𝓝 x] t) : L.Draw t a x :=
  h.congr hst (EventuallyEq.refl ..)

lemma right (h : L.Draw s a x) (hab : a =ᶠ[𝓝 x] b) : L.Draw s b x :=
  h.congr (EventuallyEq.refl ..) hab

lemma add (h : L.Draw s a x) (k : L.Draw t b x) : L.Draw (s + t) (a + b) x := by
  filter_upwards [h, k] using fun _ ⟨hs,hd⟩ ⟨ht,he⟩ =>
    ⟨hs.add ht, by rw [hs.D_add ht, hd, he, Pi.add_apply]⟩

lemma mul (h : L.Draw s a x) (hf : ∀ᶠ y in 𝓝 x, Soft f y) :
    L.Draw (f * s) (f * a + barr f * s) x := by
  filter_upwards [h, hf] using fun _ ⟨hs,hd⟩ hy =>
    ⟨hs.mul hy, (hs.D_mul hy).trans (by rw [hd]; rfl)⟩

lemma mul_hol (h : L.Draw s a x) (hf : HolAt f x) : L.Draw (f * s) (f * a) x := by
  refine (h.mul ((hol_ev hf).mono fun _ => soft)).right ?_
  filter_upwards [hol_ev hf] with y hy
  simp only [Pi.add_apply, Pi.mul_apply, barr_zero hy, zero_mul, add_zero]

lemma smul (h : L.Draw s a x) (w : ℂ) : L.Draw (w • s) (w • a) x :=
  h.mul_hol hol_const

lemma neg (h : L.Draw s a x) : L.Draw (-s) (-a) x := by simpa using h.smul (-1)

lemma sub (h : L.Draw s a x) (k : L.Draw t b x) : L.Draw (s - t) (a - b) x := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

end Draw

lemma draw (hs : ∀ᶠ y in 𝓝 x, L.Smooth s y) : L.Draw s (L.D s) x :=
  hs.mono fun _ hy => ⟨hy,rfl⟩

lemma Regular.draw (hs : L.Regular s x) : L.Draw s 0 x :=
  hs.eventually.mono fun _ hy => ⟨hy.smooth,hy.D⟩

lemma Regular.color (hs : L.Regular s x) (hf : ∀ᶠ y in 𝓝 x, Soft f y) :
    L.Draw (f * s) (barr f * s) x := by
  simpa using hs.draw.mul hf

lemma draw_zero : L.Draw 0 0 x := regular_zero.draw

lemma draw_sum {ι : Type*} {u v : ι → S → ℂ} {d : Finset ι}
    (h : ∀ i ∈ d, L.Draw (u i) (v i) x) :
    L.Draw (∑ i ∈ d, u i) (∑ i ∈ d, v i) x := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using (draw_zero (L := L) (x := x))
  | @insert i d hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-! ## Equation in tiles -/

/-- Frame for L-valued (0,1)-forms. -/
def dyed (c : Tile S) (e : S → ℂ) := bar c.symm * e

lemma Frame.dyed_ne {c : Tile S} (he : L.Frame e x) (hx : x ∈ c.target) :
    dyed c e x ≠ 0 :=
  mul_ne_zero (coords c hx).bar_ne he.2

lemma Frame.read_draw (c : Tile S) (hz : z ∈ c.source) (he : L.Frame e (c z)) :
    L.Draw s a (c z) ↔ ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ ((s / e) ∘ c) w ∧
      dm 1 ((s / e) ∘ c) w = ((a / dyed c e) ∘ c) w := by
  rw [Draw, ← c.map_nhds_eq hz, eventually_map]
  apply eventually_congr
  filter_upwards [c.open_source.eventually_mem hz, (c.continuousAt hz).eventually he.eventually]
    with w hw he
  rw [← read_soft c hw, ← he.sm_iff]
  refine and_congr_right fun hs => ?_
  rw [hs.D_frame he, barr_read c hw (hs.ratio he),
    Function.comp_apply, Pi.div_apply, eq_div_iff (he.dyed_ne (c.map_source hw)),
    dyed, Pi.mul_apply, ← mul_assoc, mul_comm (bar c.symm (c w))]

lemma Draw.regular (h : L.Draw s 0 x) : L.Regular s x := by
  obtain ⟨c,hz,rfl⟩ := Tile.exists_center x
  have he := L.here (c 0)
  rw [he.read c hz, Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [(he.read_draw c hz).mp h] with w hw
  exact differentiable_of_dm_zero (hw.1.differentiableAt (by simp)) (by rw [hw.2]; simp)

lemma draw_zero_iff : L.Draw s 0 x ↔ L.Regular s x := ⟨Draw.regular, Regular.draw⟩

lemma Draw.diff (h : L.Draw s a x) (k : L.Draw t a x) : L.Regular (s - t) x :=
  Draw.regular (by simpa using h.sub k)

/-- Smooth RHS. -/
def Clean (L : Line S) (a : S → ℂ) (x : S) : Prop :=
  ∀ c : Tile S, x ∈ c.target → ∀ e, L.Frame e x → Soft (a / dyed c e) x

lemma Draw.clean (h : L.Draw s a x) : L.Clean a x := by
  intro c hx e he
  obtain ⟨z,hz,rfl⟩ : ∃ z, z ∈ c.source ∧ c z = x :=
    ⟨_, c.map_target hx, c.right_inv hx⟩
  have k := (he.read_draw c hz).mp h
  rw [read_soft c hz]
  exact (contDiffAt_dm k.self_of_nhds.1 1).congr_of_eventuallyEq (k.mono fun _ hw => hw.2.symm)

section
omit [IsSurface S]

lemma Clean.congr (ha : L.Clean a x) (h : a =ᶠ[𝓝 x] b) : L.Clean b x :=
  fun c hx e he => (ha c hx e he).congr_of_eventuallyEq (h.symm.div (EventuallyEq.refl ..))

lemma Clean.sub (ha : L.Clean a x) (hb : L.Clean b x) : L.Clean (a - b) x := by
  intro c hx e he
  simpa only [div_eq_mul_inv, sub_mul] using! (ha c hx e he).sub (hb c hx e he)

lemma Clean.mul (ha : L.Clean a x) (hf : Soft f x) : L.Clean (f * a) x := by
  intro c hx e he
  rw [mul_div_assoc]
  exact hf.mul (ha c hx e he)

end

/-- Image under ∂̄ of smooth sections. -/
def image (L : Line S) : Submodule ℂ (S → ℂ) where
  carrier := {a | ∃ s, ∀ x, L.Draw s a x}
  zero_mem' := ⟨0,fun _ => draw_zero⟩
  add_mem' := fun ⟨s,h⟩ ⟨t,k⟩ => ⟨s + t, fun x => (h x).add (k x)⟩
  smul_mem' := fun w _ ⟨s,h⟩ => ⟨w • s, fun x => (h x).smul w⟩

lemma mem_image : a ∈ L.image ↔ ∃ s, ∀ x, L.Draw s a x := Iff.rfl

/-- ∂̄-solvability. -/
def Clear (L : Line S) : Prop :=
  ∀ a, (∀ x, L.Clean a x) → a ∈ L.image

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
