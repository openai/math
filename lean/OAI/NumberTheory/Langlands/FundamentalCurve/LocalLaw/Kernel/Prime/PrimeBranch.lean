module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.PrimeRecovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BranchAPI

/-!
# Fusion consequences at a prime

Three vertices suffice. On the branch the two probes determine the
relative state. Any fusing rotation lies in its fiber; this pins down
all zero-slice moments even on the upper endpoint. Also compare with the
self measure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}

open scoped Analysis.Langlands.Frobenius
variable {Q : D →ₜ* G} {d : UDual G → ℝ} {p q t : ℝ}

attribute [local irreducible] Edges.score

abbrev Trio := Fin 3
def price (s : ℝ) (i : Trio) := if i = 0 then s else if i = 1 then 1 else (1/2:ℝ)

lemma pos {s} (h : 0 < s) (i) : 0 < price s i := by
  unfold price; split; exact h; split <;> norm_num

def Seen (K : Kernel D G) (E : Experiments D) (s : ℝ) (u : (E.atPrice (price s)).space)
    (x : Trio → G) :=
  ∀ i j, i ≠ j →
    (E.atPrice (price s)).S i j u = K.S (price s i) (price s j) (x i) (x j)

variable (H : K.Prime E Q d)
include H

lemma sees {s} (h : 0 < s) {u x}
    (e : ∀ p : Probe D (price s), (E.atPrice (price s)).read p u = K.read p x) :
    Seen K E s u x := by
  intro i j n
  exact ((H.ord.good _ (pos h)).local_edge n u).ext (H.loc (pos h i) (pos h j) _ _)
    (isOpen_allowed ..) (fun f hf => by
      have := e ⟨i,j,f,n,hf⟩
      unfold Edges.read Kernel.read Edges.score Kernel.score at this
      exact this)

lemma states {s} (h : 0 < s) (u) : ∃ x, Seen K E s u x :=
  let ⟨x,e⟩ := (H.calls _ (pos h)).symm.realize
    (H.ord.good _ (pos h)).continuous (H.cread _ (pos h)) (E.atPrice _).full u
  ⟨x, H.sees h e⟩

lemma center : ∃ u, Seen K E 1 u 1 :=
  let ⟨u,e⟩ := (H.calls _ (pos zero_lt_one)).realize
    (H.cread _ (pos zero_lt_one)) (H.ord.good _ (pos zero_lt_one)).continuous (full_haar _) 1
  ⟨u, H.sees zero_lt_one (fun p => (e p).symm)⟩

lemma branch_events (fusion : FusionTheorem) [AtPrime D] :
    ∃ B, E.Branch (price 1) 0 1 B ∧ FusionLaws 0 1 (E.atPrice (price 1)) B :=
  have ne : (0 : Trio) ≠ 1 := by decide
  let ⟨B,hb⟩ := H.branch.branches _ (pos zero_lt_one) _ _ ne rfl rfl
  ⟨B, hb, fusion (hb.sweep ne rfl rfl (H.ord.good _ (pos zero_lt_one)))⟩

variable [AtPrime D] [T2Space G] [RowPW G] [MeasurePW G]
variable {u : (E.atPrice (price 1)).space} {x : Trio → G}

lemma predicts (e : Seen K E 1 u x) : Predicts 0 1 (E.atPrice (price 1)) u := by
  intro v h
  obtain ⟨y,f⟩ := H.states zero_lt_one v
  have k i j (n : i ≠ j) (np : ¬ isPair 0 1 i j) :
      (x i)⁻¹ * x j = (y i)⁻¹ * y j :=
    (H.read_rel (pos zero_lt_one i) (pos zero_lt_one j) ..).mp
      ((e i j n).symm.trans ((h i j n np).trans (f i j n)))
  rw [e 0 1 (by decide), f 0 1 (by decide),
    H.read_rel (pos zero_lt_one 0) (pos zero_lt_one 1)]
  simpa [mul_assoc] using congrArg₂ (· * ·)
    (k 0 2 (by decide) (by unfold isPair; decide))
    (k 2 1 (by decide) (by unfold isPair; decide))

lemma fiber (e : Seen K E 1 u x) {l} (h : Fuses 0 1 (E.atPrice (price 1)) u l) :
    Q l = (x 0)⁻¹ * x 1 := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  suffices eq : K.S (1/2) 1 (x 2) (x 1) = K.S (1/2) 1 (x 2) (x 0 * Q l) by
    have w := mul_left_cancel ((H.read_rel hp zero_lt_one ..).mp eq)
    rw [w, inv_mul_cancel_left]
  apply H.toGood.ext hp zero_lt_one
  intro f hf
  rw [← H.lift 1 (l : D)⁻¹ hp zero_lt_one (s := 1/2) (t := 1) (by simp) (by simp) hf
      (x 2) (x 0 * Q l),
    map_one, map_inv, mul_one, mul_inv_cancel_right,
    show liftTest 1 (l : D)⁻¹ f = (fun d => f (d*(l : D))) by ext; simp [liftTest]]
  have w := h 2 (by decide) (by decide) f (hf.mono (subset_univ _))
  rw [Edges.score, Edges.score, e 2 1 (by decide), e 2 0 (by decide)] at w
  unfold score
  exact w

def hole (Q : D →ₜ* G) (z : G) : Set D :=
  {a | time a = 0 ∧ Q a = z}ᶜ

lemma avoids (e : Seen K E 1 u x) :
    Avoids 0 1 (E.atPrice (price 1)) u (hole Q ((x 0)⁻¹ * x 1)) :=
  ⟨((isClosed_eq continuous_time continuous_const).inter
    (isClosed_eq Q.continuous continuous_const)).isOpen_compl,
    fun l h m => m ⟨time_ker l, H.fiber e h⟩⟩

omit H [AtPrime D] [T2Space G] [RowPW G] [MeasurePW G] [CompactSpace G]
  [IsTopologicalGroup G] in
private lemma residual (X : UDual G) (z : G) {a : ℝ} (ha : 0 ≤ a)
    (m : MeasurableSet (hole Q z)) (μ : Measure D)
    (t : μ (slice 0) = ENNReal.ofReal a) :
    moment Q X 0 μ - a • X.ρ z =
      ∫ b in slice 0, X.ρ (Q b) - X.ρ z ∂(μ.restrict (hole Q z)) := by
  have fin : μ (slice 0) < ⊤ := t ▸ ENNReal.ofReal_lt_top
  symm
  rw [Measure.restrict_restrict (isCompact_slice _).measurableSet, inter_comm,
    ← Measure.restrict_restrict m, setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_sub (f := fun x => X.ρ (Q x)) (int_slice fin ((continuous_ρ X).comp Q.continuous))
      (int_slice fin continuous_const), setIntegral_const, Measure.real,
    t, ENNReal.toReal_ofReal ha, moment]
  intro b hb
  have : time b = 0 ∧ Q b = z := not_not.mp hb
  rw [this.2, sub_self]
lemma upper (e : Seen K E 1 u x) {B} (hb : E.Branch (price 1) 0 1 B)
    (laws : FusionLaws 0 1 (E.atPrice (price 1)) B)
    {ε : ℝ} (hε : 0 < ε) {v} (hv : Tracks 0 1 (E.atPrice (price 1)) u (B (1+ε)) v)
    (X : UDual G) :
    moment Q X 0 ((B (1+ε)).S 0 1 v) =
      (K.amp Q X 1 1 + ↑(period D * ε)) • X.ρ ((x 0)⁻¹ * x 1) := by
  obtain ⟨l,f⟩ := laws.fuse u
  have pos := lt_add_of_pos_right (1:ℝ) hε
  have k := H.avoids e
  have eq := (f.excess (H.predicts e) _ k _ pos _ hv).2
  have ne : (0:Trio) ≠ 1 := by decide
  have a := H.branch.totals _ (Prime.pos zero_lt_one) _ _ ne u 0 ⟨1,time_one⟩
  have b := hb.totals _ pos _ _ ne v 0 ⟨1,time_one⟩
  have t : (E.atPrice (price 1)).S 0 1 u (slice 0) = ENNReal.ofReal (period D) := by
    simpa [price] using a
  have t' : (B (1+ε)).S 0 1 v (slice 0) = ENNReal.ofReal (period D + period D * ε) := by
    simpa [price, branchExtra, isPair, mul_add] using b
  have hp := period_nonneg (D := D)
  apply sub_left_inj (a := (period D + period D * ε) • X.ρ ((x 0)⁻¹ * x 1)) |>.mp
  rw [residual X _ (add_nonneg hp (mul_nonneg hp hε.le)) k.1.measurableSet _ t',
    ← eq, ← residual X _ hp k.1.measurableSet _ t,
    e 0 1 ne, H.show_zero X (Prime.pos zero_lt_one 0) (Prime.pos zero_lt_one 1),
    add_smul, Complex.coe_smul, add_smul, add_sub_add_right_eq_sub]
  rfl

open scoped Pointwise

private lemma self_compact (fusion : FusionTheorem) (t) {F : Set D} (c : IsCompact F)
    (s : F ⊆ slice t) (o : F ⊆ {1}ᶜ) :
    K.S 1 1 1 1 F ≤ lam F ∧ (F ⊆ hole Q 1 → lam F ≤ K.S 1 1 1 1 F) := by
  obtain ⟨B,_,laws⟩ := H.branch_events fusion
  obtain ⟨v,e⟩ := H.center
  obtain ⟨l,f⟩ := laws.fuse v
  have ql : Q l = 1 := by simpa using H.fiber e f.fuses
  have c' := c.mul (isCompact_singleton (x := (l : D)))
  have s' : F * {(l : D)} ⊆ slice t := by
    rintro _ ⟨a,ha,_,rfl,rfl⟩
    simpa [slice, time_mul] using s ha
  have inv : K.S 1 1 1 1 (F * {(l : D)}) = K.S 1 1 1 1 F := by
    have pre : (· * (l : D)) ⁻¹' (F * {(l : D)}) = F := by
      ext
      simp [Set.mul_singleton]
    have g := H.saturated zero_lt_one zero_lt_one 1 1 t l (time_ker l) ql
    apply_fun (fun μ => μ (F * {(l : D)})) at g
    rw [Measure.map_apply (by fun_prop) c'.measurableSet, pre,
      Measure.restrict_apply c.measurableSet, Measure.restrict_apply c'.measurableSet,
      inter_eq_self_of_subset_left s, inter_eq_self_of_subset_left s'] at g
    exact g.symm
  have a : Avoids 0 1 (E.atPrice (price 1)) v (hole Q 1) := by simpa using H.avoids e
  have w := f.self (H.predicts e) _ a F c o
  have ve : (E.atPrice (price 1)).S 0 1 v = K.S 1 1 1 1 := e _ _ (by decide)
  rw [ve,inv] at w
  refine ⟨w.1,fun h => w.2 ?_⟩
  rintro _ ⟨b,hb,_,rfl,rfl⟩
  simpa [hole,time_mul,ql] using h hb

lemma compare (fusion : FusionTheorem) {t} {U : Set D} (c : IsOpen U) (s : U ⊆ slice t)
    (o : U ⊆ {1}ᶜ) :
    (K.S 1 1 1 1).restrict U ≤ lam.restrict U ∧
     (U ⊆ hole Q 1 → lam.restrict U = (K.S 1 1 1 1).restrict U) := by
  have k := H.loc zero_lt_one zero_lt_one 1 1
  rw [finite_allowed] at k
  have k' := (k.loc.mono (subset_univ U)).restrict c.measurableSet
  have j := (locFin_lam.mono o).restrict c.measurableSet
  have w F (f : IsCompact F) (h : F ⊆ U) :=
    H.self_compact fusion t f (h.trans s) (h.trans o)
  have h : (K.S 1 1 1 1).restrict U ≤ lam.restrict U := k'.le_of_compact c fun F f h => by
    simpa [c.measurableSet, inter_eq_self_of_subset_left h] using (w F f h).1
  refine ⟨h, fun off => le_antisymm (j.le_of_compact c fun F f h => ?_) h⟩
  simpa [c.measurableSet, inter_eq_self_of_subset_left h] using (w F f h).2 (h.trans off)

lemma positive (fusion : FusionTheorem) {t} (ht : 0 < t) :
    lam.restrict (slice t) = (K.S 1 1 1 1).restrict (slice t) :=
  (H.compare fusion (isClopen_slice t).isOpen Subset.rfl
    (by rintro _ h rfl; exact ht.ne (time_one.symm.trans h))).2
    (fun _ h e => ht.ne (e.1.symm.trans h))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime
