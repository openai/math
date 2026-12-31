module

public import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.Jitter
public import OAI.NumberTheory.Langlands.LatticeModifications.Buzz
public import OAI.NumberTheory.Langlands.Flutter
import OAI.NumberTheory.Langlands.LatticeModifications.RiffCap
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.Lot
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# FG ordinary jitter pricing

The tail scale of each leaf is very small. At each comparison, retain
the price scale (mass); a union error from direct metric comparison
without taking the product weights into account wouldn't suffice.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Speaker
open Supply Rates EN _root_.Filter ProbabilityTheory
open scoped Ac

/- Product calculus for price-scored pairs of cuts. -/

private structure Twin {L : Type} [Lattice L] [Ranked L] (m d : ℝ) (x y : L) : Prop where
  mass : 0 ≤ m
  err : 0 ≤ d
  left : rk x ≤ m
  right : rk y ≤ Real.exp d * m
  both : 0 ≤ rk (x ⊓ y)
  fit : (1 - 4*d)*m ≤ rk (x ⊓ y)

section
variable {L L' L'' : Type} [Lattice L] [Ranked L] [Lattice L'] [Ranked L']
  [Lattice L''] [Ranked L''] {m m' d d' : ℝ} {x y : L} {x' y' : L'}

private lemma Twin.price {ε} (h : Twin m d x y) (s : 100 * d ≤ min ε 1) :
    rdist x y ≤ ε * m := by
  obtain ⟨se,s1⟩ := le_min_iff.mp s
  have e : Real.exp d ≤ 1 + 2*d := by
    have k := Real.add_one_le_exp (-d)
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at k
    by_contra! z
    nlinarith [h.err]
  unfold rdist gap
  rw [inf_comm y]
  have k : 10*d ≤ ε := by linarith [h.err]
  linarith [h.left,h.right,h.fit,mul_le_mul_of_nonneg_right e h.mass,
    mul_le_mul_of_nonneg_right k h.mass]

private lemma Twin.map (h : Twin m d x y) {f : L → L'} (mono : Monotone f)
    (rkf : ∀ a, rk (f a) = rk a) : Twin m d (f x) (f y) := by
  have e : rk (x ⊓ y) ≤ rk (f x ⊓ f y) :=
    (rkf _).ge.trans (rk_mono (le_inf (mono inf_le_left) (mono inf_le_right)))
  exact ⟨h.mass,h.err,(rkf x).le.trans h.left,(rkf y).le.trans h.right,
    h.both.trans e,h.fit.trans e⟩

private lemma Twin.prod (h : Twin m d x y) (h' : Twin m' d' x' y')
    {f : L → L' → L''}
    (mono : ∀ {a b a' b'}, a ≤ b → a' ≤ b' → f a a' ≤ f b b')
    (rkf : ∀ a b, rk (f a b) = rk a * rk b) :
    Twin (m*m') (d+d') (f x x') (f y y') := by
  have e : rk (x ⊓ y) * rk (x' ⊓ y') ≤ rk (f x x' ⊓ f y y') :=
    (rkf _ _).ge.trans (rk_mono (le_inf (mono inf_le_left inf_le_left)
      (mono inf_le_right inf_le_right)))
  have pos := mul_nonneg h.both h'.both
  have mm := mul_nonneg h.mass h'.mass
  refine ⟨mm,add_nonneg h.err h'.err,?_,?_,pos.trans e, le_trans ?_ e⟩
  · rw [rkf]
    exact mul_le_mul h.left h'.left (h'.both.trans (rk_mono inf_le_left)) h.mass
  · rw [rkf,Real.exp_add,mul_mul_mul_comm (Real.exp _)]
    exact mul_le_mul h.right h'.right (h'.both.trans (rk_mono inf_le_right))
      (mul_nonneg (Real.exp_pos _).le h.mass)
  · by_cases hd : 1 - 4*(d+d') ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hd mm).trans pos
    have hd' : 0 ≤ 1 - 4*d' := by linarith [h.err]
    have score : 1 - 4*(d+d') ≤ (1 - 4*d)*(1 - 4*d') := by
      linarith [mul_nonneg h.err h'.err]
    apply (mul_le_mul_of_nonneg_right score mm).trans
    rw [mul_mul_mul_comm]
    exact mul_le_mul h.fit h'.fit (mul_nonneg hd' h'.mass) h.both
end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}] {o : Outpost B}

omit [BT.AptAPI] in
private lemma Twin.weave (hr : o.vox.RankLaw)
    {ι : Type} [Fintype ι] {A : ι → Lab B.K} {L} (p : Lab.Parts L A)
    {x y : ∀ i, o.vox.cuts (A i)} {m d : ι → ℝ}
    (h : ∀ i, Twin (m i) (d i) (x i) (y i)) :
    Twin (∏ i, m i) (∑ i, d i) (o.vox.weave.weave p x) (o.vox.weave.weave p y) := by
  refine o.vox.weave.weave_induct₂ _ p x y
    (fun s _ a b => Twin (∏ i ∈ s, m i) (∑ i ∈ s, d i) a b) ?_ ?_ ?_
  · have z : rk o.vox.weave.unit = 1 := hr.weave.unit
    constructor <;> simp [z]
  · intro i s hi C a b hab
    rw [Finset.prod_cons, Finset.sum_cons]
    refine (h i).prod hab ?_ hr.weave.mul
    intro _ _ _ _ le le'
    exact (o.rep.fiber.tensIso (A i) C).sub.monotone (Sb.tensor_mono le le')
  · intro _ _ _ e _ _ hy
    exact hy.map (o.rep.fiber.gate e).sub.monotone (hr.weave.act e)


omit [BT.AptAPI] in
private lemma Twin.tuck (hr : o.vox.RankLaw)
    {ι : Type} {A : ι → Lab B.K} {s : Finset ι}
    {x y : ∀ i, o.vox.cuts (A i)} (m d : ι → ℝ)
    (h : ∀ i ∈ s, Twin (m i) (d i) (x i) (y i)) :
    Twin (∏ i ∈ s, m i) (∑ i ∈ s, d i) (o.vox.weave.tuck x s) (o.vox.weave.tuck y s) := by
  rw [← Finset.prod_attach, ← Finset.sum_attach]
  exact Twin.weave hr _ (fun i : s => h i i.prop)

section
omit [GenericKit] [VelocityKit] [BT.AptAPI]
open _root_.MeasureTheory
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {f g : Score L} {m : Micro}

private lemma tremor (h : f.Flutter g (1 / m.peak ^ 6)) (s : ℝ) :
    gap (f.ge (s + m.peak⁻¹)) (g.ge s) ≤ m.tail / m.peak := by
  calc
    _ ≤ (f.diffLaw g).real (Set.Ici m.peak⁻¹) := by
      rw [← Score.pairLaw_gap, Score.diffLaw, measureReal_def, measureReal_def,
        Measure.map_apply (by fun_prop) measurableSet_Ici]
      refine measureReal_mono ?_
      rintro x ⟨(a : s + m.peak⁻¹ ≤ x.1), (b : x.2 < s)⟩
      show m.peak⁻¹ ≤ x.1 - x.2
      linarith
    _ ≤ _ := by
      obtain ⟨v,vb,e⟩ := h
      rw [e,Micro.tail_eq_leading]
      exact narrow_noise m.peak_ge_one_always ((le_div_iff₀ (by positivity)).mp vb)

private lemma tremor_twin {y}
    (w : m.Whisper) (h : g.Flutter f (1 / m.peak ^ 6))
    (r : ∀ q, rk (f.ge (m.peak ^ 2 + q)) = m.leafTail q)
    (le : g.ge (m.peak ^ 2 + m.peak⁻¹) ≤ y)
    (lo : y = g.ge (m.peak ^ 2 + m.peak⁻¹) ∨ rk y ≤ m.tail) :
    Twin m.tail m.peak⁻¹ (f.ge (m.peak ^ 2 + 0)) y := by
  have n : rk (f.ge (m.peak ^ 2 + 0)) ≤ m.tail :=
    (r 0).le.trans m.leafTail_zero_bound
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp m.peak⁻¹) m.tail_pos.le
  refine ⟨m.tail_pos.le,by positivity,n,?_,rk_nonneg _,?_⟩
  · rcases lo with rfl|l
    · have c := tremor h (m.peak ^ 2)
      unfold gap at c
      rw [div_eq_mul_inv] at c
      rw [add_zero] at n
      exact le_trans (by
        linarith [rk_mono (inf_le_right (a := g.ge (m.peak^2 + m.peak⁻¹))
          (b := f.ge (m.peak^2)))]) e
    · nlinarith [m.tail_pos, inv_pos.mpr m.peak_pos]
  · have c := tremor h.symm (m.peak ^ 2 + m.peak⁻¹)
    rw [gap,div_eq_mul_inv,add_assoc,r] at c

    have s : m.peak ^ 2 + 0 ≤ m.peak ^ 2 + (m.peak⁻¹ + m.peak⁻¹) := by
      linarith [inv_pos.mpr m.peak_pos]
    linarith [w.tail, rk_mono (inf_le_inf (f.ge_antitone s) le)]

@[expose] public def Soft (m : Micro) (f : Score L) (y : L) : Prop :=
  ∃ g : Score L, g.Flutter f (1 / m.peak ^ 6) ∧
    g.ge (m.peak ^ 2 + m.peak⁻¹) ≤ y ∧ (y = g.ge (m.peak ^ 2 + m.peak⁻¹) ∨ rk y ≤ m.tail)
end

variable {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {D ε : ℝ} {e e' : Terrain l y} {A : Badges} {z : Badge → ℕ} {Z : Finset ℕ}
  {P : e.venue.Pose Z} {P' : e'.venue.Pose Z}

@[expose] public def SoftChip (o : Outpost B) (b : Badge) (m : Micro)
    (u : ∀ j, S.chassis.Songs o.p m j)
    (v : o.vox.cuts (S.chassis.keptLab B.rates b.chip m ⊤)) : Prop :=
  ∃ ys : ∀ j, o.vox.cuts (S.chassis.leafLab B.rates b.chip m j),
    v = o.vox.weave.tuck ys _ ∧ ∀ j, Soft m (o.vox.signal b.chip (u j)) (ys j)

omit [BT.AptAPI] in
private lemma twin_chip (hr : o.vox.RankLaw) {b : Badge} {m : Micro}
    {u : ∀ j, S.chassis.Songs o.p m j} {v}
    (w : m.Whisper) (hv : SoftChip o b m u v)
    (loud : ∀ j, (o.vox.vibe (u j)).Taut b.chip) :
    Twin m.mass (m.peak⁻¹ * Fintype.card m.Leaf) (o.vox.chip b.chip ⊤ u 0) v := by
  obtain ⟨ys,rfl,soft⟩ := hv
  let s := (⊤ : TrimBits).leaves m
  have mm : m.mass = ∏ _j ∈ s, m.tail := by simp [s, Micro.mass]
  have dd : m.peak⁻¹ * Fintype.card m.Leaf = ∑ _j ∈ s, m.peak⁻¹ := by simp [s,mul_comm]
  rw [mm,dd,Vox.chip]
  refine Twin.tuck hr _ _ ?_
  intro j _
  obtain ⟨g,fg,le,lo⟩ := soft j
  have fee : m.fee 0 j = 0 := by cases j <;> rfl
  rw [fee, o.vox.leaf_eq b.chip (loud j)]
  refine tremor_twin w fg (fun q => ?_) le lo
  rw [← o.vox.leaf_eq _ (loud j)]
  exact hr.rk_leaf _ _ _ (loud j)

private abbrev zm (i : Sigil) := zoomMicro i.2

/-- The FG price of a replacement assemblement. -/
public lemma Audible.price (h : Audible D ε e A z P) (hD : ∀ m : Micro, D ≤ m.M → m.Whisper)
    (hv : o.vocal.Good) (hz : A.slots ⊆ Z)
    (x : ∀ i, o.vox.cuts (S.chassis.brocade B.rates Badge.chip (fun i => zoomMicro i.2) ⊤ i))
    (soft : ∀ b ∈ A, ∀ hb, SoftChip o b (zoomMicro (z b))
      (P.songs e.sched b hb _) (x (b,z b))) :
    rdist (o.vox.rect e (A.withZoom z) P) (o.vox.weave.tuck x (A.withZoom z)) ≤
      ε * (A.withZoom z).mass := by
  have hr := hv.rankLaw o.choir o.tuner
  refine Twin.price ?_ h.1
  have mm : (A.withZoom z).mass = ∏ i ∈ A.withZoom z, (zm i).mass := by
    rw [Sigils.mass_withZoom]
    unfold Badges.mass Badges.withZoom
    rw [Finset.prod_image]
    · rfl
    · exact fun _ _ _ _ e => congrArg Prod.fst e
  have dd : jitter A z = ∑ i ∈ A.withZoom z, (zm i).peak⁻¹ * Fintype.card (zm i).Leaf := by
    rw [Badges.withZoom,Finset.sum_image, ← Finset.sum_attach]
    · rfl
    · exact fun _ _ _ _ e => congrArg Prod.fst e
  rw [mm,dd]
  unfold Vox.rect Vox.panelCut
  refine Twin.tuck hr _ _ ?_
  intro i hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
  have bh : b.slot ∈ Z := hz (Finset.mem_image_of_mem _ hb)
  rw [Vox.signalCut_eq (hi := bh)]
  obtain ⟨hd,air,clr⟩ := h.2 b hb
  exact twin_chip hr (hD _ hd) (soft b hb bh) (fun j => air.taut (clr bh j))



private lemma calmPair (hv : o.vocal.Good) {A : Lab B.K} (m : Micro)
    (x y : Tits (State o.geo A)) (h : dist x y ≤ 1 / m.peak ^ 3) :
    (o.vocal.score x).Flutter (o.vocal.score y) (1 / m.peak ^ 6) := by
  refine ⟨(dist x y ^ 2).toNNReal, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ (sq_nonneg _)]
    refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
    rw [div_pow,one_pow,← pow_mul]
  · obtain ⟨c,g,e⟩ := hv.pair x y
    have r := g.map_linear 1 (-1)
    rw [Score.diffLaw,e]
    simpa [sub_eq_add_neg] using r

private lemma softChip (hv : o.vocal.Good) (b : Badge) (m : Micro)
    (u v : ∀ j, S.chassis.Songs o.p m j)
    (loud : ∀ j, (o.vox.vibe (v j)).Taut b.chip)
    (dist_le : ∀ j, dist ((o.vox.vibe (u j)).voltage b.chip).dir
      ((o.vox.vibe (v j)).voltage b.chip).dir ≤ 1 / m.peak ^ 3) :
    SoftChip o b m u (o.vox.chip b.chip ⊤ v 0) := by
  unfold Vox.chip
  refine ⟨_, rfl, fun j => ?_⟩
  have fee : m.fee 0 j = 0 := by cases j <;> rfl
  rw [fee]
  refine ⟨o.vox.signal b.chip (v j), (calmPair hv _ _ _ (dist_le j)).symm, ?_, Or.inr ?_⟩
  · rw [o.vox.leaf_eq _ (loud j)]
    apply Score.ge_antitone
    gcongr
    positivity
  · rw [(hv.rankLaw _ _).rk_leaf _ _ _ (loud j)]
    exact m.leafTail_zero_bound

public lemma Amplifies.fidelity (h : Amplifies o l y) (hv : o.vocal.Good) :
    Fidelity o l y := by
  obtain ⟨D,hD⟩ : ∃ D : ℝ, ∀ m : Micro, D ≤ m.M → m.Whisper := by
    obtain ⟨s,hs,b⟩ := Micro.whispers
    obtain ⟨D,d⟩ := mem_atTop_sets.mp hs
    exact ⟨D, fun m hm => b (show m.M ∈ s from d _ hm)⟩
  refine ⟨h,D,?_⟩
  intro ε e e' A z Z P P' ha ha' hd hz
  unfold Vox.rect Vox.panelCut
  refine ha.price hD hv hz _ ?_
  intro b hb bs
  rw [Vox.signalCut_eq (hi := bs)]
  obtain ⟨-,air,clr⟩ := ha'.2 b hb
  exact softChip hv b _ _ _ (fun j => air.taut (clr bs j)) (hd b hb bs)

end OAI.NumberTheory.Langlands.LatticeModifications.Speaker
