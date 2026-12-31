module

public import OAI.NumberTheory.Langlands.Probe.TraceAt
public import OAI.NumberTheory.Langlands.Price.RelationAPI
import OAI.NumberTheory.Langlands.Euler.Degree
import OAI.NumberTheory.Langlands.Price.PolyHolo
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Trace comparison

A family of prices A in probe coordinates is given on the interior trace
through w and at real points, continuous at real points. If the price
at each sample point controls the probe evaluation there, then at
w it controls the probe price itself. Phase offsets are preserved.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Trace
open DG Probe Filter Topology CategoryTheory

variable {β : Type} [TopologicalSpace β]
    {σ : Type} [Fintype σ] {g : σ → ℕ}
    {C D : DGCat.{0}} [Stable C] [Stable D] {B : TriCat.{0}}
    {Γ : β → D.triCat ⥤ B} {P : Price B}
    {A : (σ → ℂ) → Price C.triCat} {V : (σ → ℂ) → Price D.triCat}
    {F : Enh C D} {a b : ℝ} {w : σ → ℂ}


public structure Reading (v : β → σ → ℚ) (g : σ → ℕ) (Γ : β → D.triCat ⥤ B)
    (P : Price B) (V : (σ → ℂ) → Price D.triCat) : Prop where
  continuous : Continuous (real ∘ v)
  dense : DenseRange (real ∘ v)
  complete {z} : z ∈ upper → (V z).Complete
  continuousOn : ContinuousOn V upper
  charge (X) :
    ∃ p : MvPolynomial σ ℂ, (∀ i, p.degreeOf i ≤ g i) ∧
      (∀ x, P.Z ((Γ x).obj X) = p.eval (fun i => (v x i : ℂ))) ∧
      ∀ z ∈ upper, (V z).Z X = p.eval (-z)
  recover_ge {z p X} (hz : z ∈ upper) (y) :
    (∀ᶠ x in 𝓝 y, P.Ge p ((Γ x).obj X)) →
      (V z).Ge (p - left g z (real (v y))) X
  recover_low {z p X} (hz : z ∈ upper) (y) :
    (∀ᶠ x in 𝓝 y, P.Low p ((Γ x).obj X)) →
      (V z).Low (p + right g z (real (v y))) X
  recover_mass {z} (hz : z ∈ upper) :
    ∃ (s : Finset β) (K : ℝ), 0 < K ∧
      ∀ X (e : ℝ), 0 ≤ e → (∀ x ∈ s, P.mass ((Γ x).obj X) ≤ e) → (V z).mass X ≤ K * e

public structure Input (v : β → σ → ℚ) (Γ : β → D.triCat ⥤ B) (P : Price B)
    (A : (σ → ℂ) → Price C.triCat) (V : (σ → ℂ) → Price D.triCat)
    (F : Enh C D) (a b : ℝ) (g : σ → ℕ) (w : σ → ℂ) : Prop where
  mem : w ∈ upper
  complete : (A w).Complete
  holo : Price.HoloOn (fun z => A (traceAt w 0 z)) Price.uhp
  model : Reading v g Γ P V
  cont (x : σ → ℝ) : ContinuousAt A (fun i => x i)
  disp : ∃ k, ∀ z ∈ Price.uhp, ∀ x : β,
    (A (traceAt w 0 z)).Disp (A (fun i => -↑(real (v x) i))) k
  mass : ∃ k, ∀ X, (V w).mass (F.h.obj X) ≤ k * (A w).mass X
  ge (x : β) {p X} : (A (fun i => -↑(real (v x) i))).Ge p X →
    P.Ge (p - a) ((Γ x).obj (F.h.obj X))
  low (x : β) {p X} : (A (fun i => -↑(real (v x) i))).Low p X →
    P.Low (p + b) ((Γ x).obj (F.h.obj X))

variable {v : β → σ → ℚ} (h : Input v Γ P A V F a b g w)
include h

private theorem bound {u} (hu : u ∈ upper) {x k}
    (d : ∀ᶠ y in 𝓝 x, (A u).Disp (A (fun i => -↑(real (v y) i))) k) :
    (∀ p, a + k + left g u (real (v x)) < p → (A u).SendsHigh (V u) F.h p) ∧
    (∀ p, b + k + right g u (real (v x)) < p → (A u).SendsLow (V u) F.h p) :=
  ⟨fun p hp t X high =>
      (h.model.recover_ge hu x (d.mono fun y f => h.ge y (f.ge ((A u).high_ge high))))
        (by linarith),
    fun p hp t X low =>
      (V u).low_mono (h.model.recover_low hu x (d.mono fun y f => h.low y (f.low low)))
        (by linarith)⟩

private theorem coarse :
    ∃ k, ∀ z ∈ Price.uhp, (A (traceAt w 0 z)).Strict (V (traceAt w 0 z)) F.h k := by
  obtain ⟨k,d⟩ := h.disp
  refine ⟨max a b + k + dim g + 1, fun z hz => ?_⟩
  have hw := traceAt_upper h.mem 0 hz
  obtain ⟨x⟩ := h.model.dense.nonempty
  obtain ⟨l,r⟩ := bound h hw (x := x) (.of_forall (d z hz))
  exact ⟨l _ (by linarith [le_max_left a b,left_le g hw (real (v x))]),
    r _ (by linarith [le_max_right a b,right_le g hw (real (v x))])⟩

private theorem pair (s : σ → ℝ) {p : (σ → ℝ) → Prop} (n : ∀ᶠ x in 𝓝 s, p x) :
    ∃ l r, (∀ i, real (v l) i < s i) ∧ (∀ i, s i < real (v r) i) ∧
      p (real (v l)) ∧ p (real (v r)) := by
  rw [nhds_pi] at n
  obtain ⟨_,_,t,ht,le⟩ := mem_pi.mp n
  choose u w m sub using fun i => mem_nhds_iff_exists_Ioo_subset.mp (ht i)
  have ex (a b : σ → ℝ) (lt : ∀ i, a i < b i) : ∃ x, ∀ i, real (v x) i ∈ Set.Ioo (a i) (b i) := by
    simpa using h.model.dense.exists_mem_open
      (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo))
      (Set.univ_pi_nonempty_iff.mpr fun i => Set.nonempty_Ioo.mpr (lt i))
  obtain ⟨l,L⟩ := ex u s (fun i => (m i).1)
  obtain ⟨r,R⟩ := ex s w (fun i => (m i).2)
  exact ⟨l,r,fun i => (L i).2, fun i => (R i).1,
    le (fun i _ => sub i ⟨(L i).1,(L i).2.trans (m i).2⟩),
    le (fun i _ => sub i ⟨(m i).1.trans (R i).1,(R i).2⟩)⟩

private theorem edge (r : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ z in 𝓝[Price.uhp] (r:ℂ),
      (A (traceAt w 0 z)).SendsHigh (V (traceAt w 0 z)) F.h (a+d) ∧
      (A (traceAt w 0 z)).SendsLow (V (traceAt w 0 z)) F.h (b+d) := by
  let s := spot w (r+0)
  let neg (x : σ → ℝ) (i) : ℂ := -x i
  have c : ContinuousAt A (neg s) := by
    simpa [neg] using h.cont (-s)
  have l : Tendsto (traceAt w 0) (𝓝[Price.uhp] (r:ℂ)) (𝓝 (neg s)) := by
    simpa [neg,s] using tendsto_pi_nhds.mpr (traceAt_edge w 0 r)
  have n := Price.tendsto_iff.mp (c.tendsto.comp
    ((show Continuous neg by unfold neg; fun_prop).tendsto s)) (d/4) (by positivity)
  obtain ⟨x,y,hx,hy,nx,ny⟩ := pair h s n.eventually_nhds
  have u : 0 < d/2 := by positivity
  filter_upwards [Price.tendsto_iff.mp (c.tendsto.comp l) (d/4) (by positivity),
    self_mem_nhdsWithin, (trace_left g h.mem hx).eventually (gt_mem_nhds u),
    (trace_right g hy).eventually (gt_mem_nhds u)] with z p hz zx zy
  have t := traceAt_upper h.mem 0 hz
  exact ⟨(bound h t (((h.model.continuous.tendsto x).eventually nx).mono fun _ e =>
      p.disp.symm.trans e.disp)).1 _ (by linarith),
    (bound h t (((h.model.continuous.tendsto y).eventually ny).mono fun _ e =>
      p.disp.symm.trans e.disp)).2 _ (by linarith)⟩

public theorem Input.send [Price.RelationAPI] :
    (A w).SendsHigh (V w) F.h a ∧ (A w).SendsLow (V w) F.h b := by
  obtain ⟨k,m⟩ := coarse h
  let R z := A (traceAt w 0 z)
  let S z := V (traceAt w 0 z)
  have i : Complex.I ∈ Price.uhp := by show 0 < Complex.I.im; simp
  have seed (z) (e : traceAt w 0 z = w) (hz : z ∈ Price.uhp) :
      (R z).Complete ∧ (S z).Complete ∧ (R z).MapBounded (S z) F.h :=
    ⟨by unfold R; rw [e]; exact h.complete,
      h.model.complete (traceAt_upper h.mem 0 hz), ⟨k,(m z hz).sends⟩,
      by unfold R S; rw [e]; exact h.mass⟩
  have poly : Price.IsPolyOn S Price.uhp (dim g) := by
    choose p deg _ eval using h.model.charge
    let x : σ → ℂ := -(fun i => ↑(spot w 0 i))
    let y : σ → ℂ := fun i => ((w i).im : ℂ)
    refine ⟨(fun X => Euler.line (-x) (-y) (p X)), ?_, ?_, ?_⟩
    · exact h.model.continuousOn.comp (by show ContinuousOn (fun z => x + z • y) _; fun_prop)
        (fun _ hz => traceAt_upper h.mem 0 hz)
    · intro z hz X
      unfold S
      rw [eval X _ (traceAt_upper h.mem 0 hz), Euler.eval_line, smul_neg, ← neg_add]
      rfl
    · exact fun X => (Euler.natDegree_line_le ..).trans (total_le_dim g (deg X))
  have holo := poly.holoOn
  rw [← traceAt_zero w]
  exact ⟨(Price.RelationAPI.high R S F).halfPlane h.holo holo
      ⟨_,i,seed _ (traceAt_zero w) i⟩ ⟨k,fun z hz => (m z hz).high⟩
      ⟨∅, Set.countable_empty, fun r _ d hd => (edge h r (sub_pos.mpr hd)).mono
        fun _ t => (add_sub_cancel a d ▸ t.1)⟩ _ i,
    (Price.RelationAPI.low R S F).halfPlane h.holo holo
      ⟨_,i,seed _ (traceAt_zero w) i⟩ ⟨k,fun z hz => (m z hz).low⟩
      ⟨∅, Set.countable_empty, fun r _ d hd => (edge h r (sub_pos.mpr hd)).mono
        fun _ t => (add_sub_cancel b d ▸ t.2)⟩ _ i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Trace
