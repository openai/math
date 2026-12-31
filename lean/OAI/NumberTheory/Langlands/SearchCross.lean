module

public import OAI.NumberTheory.Langlands.Search.Ignite
public import OAI.NumberTheory.Langlands.AR.Cross
import OAI.NumberTheory.Langlands.PrismSandwich
import OAI.NumberTheory.Langlands.BTEnergy
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Payments from a large-width coincidence

A pair of narrow flags in Y are images of a pair of flags in X.
Suppose the large flags specialize to the same point. If the
projection is injective on the first support, it likely remains so
over most of a specialization window, with the total exceptional
length summed over places controlled by height of a support proxy.

On a band growing exponentially we ask this price to be subexponential.
This allows failures on a negligible set. Thus the narrow pair yields
a spark of the required size.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

variable {V : Type} {n : V → ℝ} {R : AR n} {s : R.Stationary}
  {X Y : R.C} (π : Mor X Y)
  (F : Score (Sb (R.gen X))) (f : Score (Sb (R.gen Y)))

/-- Projecting a normalized flag along an arithmetic morphism. -/
structure Crosses : Prop where
  wide : F.InRange 0 1
  small : f.InRange 0 1
  levels (t) : 0 < t → (R.gen.map π).push (F.ge t) = f.ge t

namespace Crosses

variable {π F f} {v : V} {P : R.Room s v X} {Q : R.Room s v Y}
  {α : ℝ} {x : P} {y : Q}

lemma levels_scale (h : Crosses π F f) (ha : 0 < α) {t : ℝ} (ht : 0 < t) :
    (R.gen.map π).push ((F.scale α).ge t) = (f.scale α).ge t := by
  rw [Score.ge_scale _ ha, Score.ge_scale _ ha, h.levels _ (div_pos ht ha)]

private lemma box (h : F.InRange 0 1) (ha : 0 ≤ α) : (F.scale α).InRange 0 α := by
  simpa only [mul_zero, mul_one] using h.scale ha

private lemma mem (h : F.InRange 0 1) (ha : 0 ≤ α) (hx : P.prism.Sends (F.scale α) x) :
    x ∈ Set.Icc 0 (shift 0 α) :=
  ⟨P.prism.sends_zero.mono hx (box h ha).1,
   hx.mono (P.prism.sends_constant _) (box h ha).2⟩

lemma rk_le (h : Crosses π F f) (ha : 0 < α)
    (hx : P.prism.Sends (F.scale α) x) (hy : Q.prism.Sends (f.scale α) y) :
    rk y ≤ rk x := by
  have hd : gap y (shift 0 0) ≤ gap x (shift 0 0) := by
    apply gap_le_of_drop (fun t => rk ((f.scale α).gt t))
    · exact fun _ _ _ hst => hy.sandwich.drop_upper hst
    · intro t u ht hu
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hu.le))
        (hx.drop_lower hu.le)
      refine (rk_mono ((f.scale α).gt_le_ge u)).trans ?_
      rw [← h.levels_scale ha (ht.trans_lt hu)]
      exact (len R.G).sb_push_le ..
  rwa [gap, gap, shift_zero, shift_zero, inf_eq_right.mpr (mem h.wide ha.le hx).1,
    inf_eq_right.mpr (mem h.small ha.le hy).1, P.rk_zero, Q.rk_zero, sub_zero, sub_zero] at hd

lemma image (h : Crosses π F f) (ha : 0 < α)
    (hx : P.prism.Sends (F.scale α) x) (hy : Q.prism.Sends (f.scale α) y) :
    ((R.winAt v 0 α).map π).push (P.cut 0 α x) ≤ Q.cut 0 α y :=
  AR.push_cut_sends π hx hy (fun _ => (box h.wide ha.le).ge_eq_bot)
    (fun _ ht => (h.levels_scale ha ht).le)

variable {G : Score (Sb (R.gen X))} {g : Score (Sb (R.gen Y))}
  {U u : Sb (R.gen X)} {err : ℝ}

/-- One local payment. The error bound degrades with the tolerated loss per length. -/
lemma heat (h : Crosses π F f) (h' : Crosses π G g) (ha : 0 < α)
    (hs : F.gt 0 ≤ U) (hk : U ⊓ (R.gen.map π).ker = ⊥)
    (heq : P.prism.send (F.scale α) = P.prism.send (G.scale α))
    (he : 0 < err) (hd : dist U u ≤ err^2 / 8)
    (hl : R.loss v π u ⊥ 0 α ≤ α * (err^2 / 8)) :
    Heat Q.prism α err f g := by
  have hx := P.prism.sends_bounded (box h.wide ha.le).bounded
  have hx' := P.prism.sends_bounded (box h'.wide ha.le).bounded
  rw [← heq] at hx'
  have hy := Q.prism.sends_bounded (box h.small ha.le).bounded
  have hz := Q.prism.sends_bounded (box h'.small ha.le).bounded
  refine ⟨h.small.bounded, h'.small.bounded, ha, le_of_sq_le_sq ?_ (by positivity)⟩
  refine (AR.cross_dist π ha.le (mem h.wide ha.le hx)
    (mem h.small ha.le hy) (mem h'.small ha.le hz) ?_ hk
    (le_inf (h.image ha hx hy) (h'.image ha hx' hz))
    (h.rk_le ha hx hy) (h'.rk_le ha hx' hz) u).trans ?_
  · refine AR.cut_sends_le_sp hx (fun _ => (box h.wide ha.le).ge_eq_bot) (fun t ht => ?_)
    rw [Score.ge_scale _ ha]
    exact (F.ge_le_gt (div_pos ht ha)).trans hs
  · rw [show (α * err)^2 = 4 * α * (α * (err^2 / 8) + α * (err^2 / 8)) by ring]
    gcongr

end Crosses

variable {π F f} (B : R.Rooms s)

/-- Crossings priced together. Common wide proxy of the old support is crucial. -/
def Lane (f : Score (Sb (R.gen Y))) (g : V → Score (Sb (R.gen Y)))
    (α : V → ℝ) (W : Set V) (ε C : ℝ) : Prop :=
  ∃ X, ∃ π : Mor X Y, ∃ F, ∃ U u : Sb (R.gen X),
    Crosses π F f ∧ F.gt 0 ≤ U ∧ U ⊓ (R.gen.map π).ker = ⊥ ∧
    dist U u ≤ ε ∧ (-C : EReal) ≤ R.d X u ∧
    ∀ v ∈ W, ∃ G, Crosses π G (g v) ∧
      (B v X).prism.send (F.scale (α v)) = (B v X).prism.send (G.scale (α v))

variable {B} {err : ℝ} {g : V → Score (Sb (R.gen Y))}

lemma Lane.sum (hflat : R.Flat) {α : V → ℝ} {W : Set V} {C : ℝ} (he : 0 < err)
    (h : Lane B f g α W (err^2 / 8) C) (ha : ∀ v, 0 < α v)
    (s₀ : Finset V) (hs : ∀ v ∈ s₀, v ∈ W ∧ ¬ Heat (B v Y).prism (α v) err f (g v)) :
    ∑ v ∈ s₀, n v * α v ≤ C / (err^2 / 8) := by
  obtain ⟨_,π,F,U,u,hf,hs',hk,hd,hu,hG⟩ := h
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (fun v hv => ?_)) (hflat.sum_loss π hu s₀ (fun _ => 0) α)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (R.n_pos v).le
  obtain ⟨G, hg, heq⟩ := hG _ (hs _ hv).1
  exact le_of_not_ge fun hl => (hs _ hv).2 (hf.heat hg (ha _) hs' hk heq he hd hl)

open Filter Real Topology PNT

variable (B)

/-- A crossing regime indexed by log-prime upper bound. -/
def Highway (S : Size V) (A : Set V) (k s : ℝ)
    (f : Score (Sb (R.gen Y))) (g : V → Score (Sb (R.gen Y))) : Prop :=
  ∀ ε, 0 < ε → ∃ C : ℝ → ℝ, Tendsto (fun X => C X / exp X) atTop (𝓝 0) ∧
    ∀ᶠ X in atTop, Lane B f g (fun v => k * exp s * S.L v) (A ∩ {v | S.L v ≤ X}) ε (C X)

variable {B} {S : Size V} {A : Set V} {k z a b : ℝ}

open Classical in
lemma Highway.sparse (h : Highway B S A k z f g)
    (hflat : R.Flat) (he : 0 < err) (hk : 0 < k) (a b : ℝ) :
    let G := {v | Heat (B v Y).prism (k * exp z * S.L v) err f (g v)}
    Tendsto (fun X =>
      S.total ((A \ G).indicator n) (Set.Ico (X+a) (X+b)) / exp X) atTop (𝓝 0) := by
  intro G
  obtain ⟨C,ht,hevent⟩ := h (err^2/8) (by positivity)
  have ht' : Tendsto (fun X => C (X+b) / exp (X+b) * exp b / (err^2/8) / (k*exp z))
      atTop (𝓝 0) := by
    simpa using (((ht.comp (tendsto_atTop_add_const_right _ b tendsto_id)).mul_const
      (exp b)).div_const (err^2 / 8)).div_const (k*exp z)
  refine squeeze_zero' ?_ ?_ ht'
  · exact Eventually.of_forall fun _ => div_nonneg (Finset.sum_nonneg fun v _ =>
      mul_nonneg (S.L_pos _).le (Set.indicator_nonneg (fun i _ => (R.n_pos i).le) v)) (exp_pos _).le
  filter_upwards [(tendsto_atTop_add_const_right _ b tendsto_id).eventually hevent] with X hX
  simp only [id_eq] at hX
  let T := S.window (Set.Ico (X+a) (X+b))
  have hm := hX.sum hflat he (fun v => mul_pos (by positivity) (S.L_pos v))
    (T.filter (· ∈ A \ G)) (by
      intro v hv
      obtain ⟨hvT,hvA,hvG⟩ := Finset.mem_filter.mp hv
      exact ⟨⟨hvA, ((S.mem_window bddAbove_Ico).mp hvT).2.le⟩, hvG⟩)
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div]
  calc
    _ = (∑ v ∈ T.filter (· ∈ A \ G), n v * (k * exp z * S.L v)) / exp X := by
      rw [Size.total, Finset.sum_mul, Finset.sum_filter]
      exact congrArg (· / _) (Finset.sum_congr rfl fun v _ => by
        rw [smul_eq_mul, Set.indicator]
        split <;> ring)
    _ ≤ _ := (div_le_div_of_nonneg_right hm (exp_pos X).le).trans_eq (by
      rw [exp_add]
      field_simp)

lemma Heat.symm {L X : Type} [CompleteLattice L] [Ranked L]
    [Lattice X] [Ranked X] [BT X] {o : X}
    {P : Prism L o} {f g : Score L} {α : ℝ}
    (h : Heat P α err f g) : Heat P α err g f :=
  ⟨h.2.1, h.1, h.2.2.1, by rw [d₂_comm]; exact h.2.2.2⟩

lemma Highway.fuel (h : Highway B S A k z f g)
    (hflat : R.Flat) {r d} (hp : HasPrimeLaw r S (A.indicator n) d)
    (he : 0 < err) (hk : 0 < k) (hab : a ≤ b) :
    Fuel n (k*d * (exp b - exp a)) (fun X v α =>
      v ∈ A ∧ z + S.L v - X ∈ Set.Ico a b ∧ Heat (B v Y).prism α err f (g v)) := by
  refine Fuel.primes hp (s := z) hk.le hab
    (fun _ => {v | Heat (B v Y).prism (k * exp z * S.L v) err f (g v)}) ?_ ?_
  · simpa only [add_sub_assoc] using h.sparse hflat he hk (a-z) (b-z)
  · exact Eventually.of_forall fun _ _ hv hv' => ⟨hv.1,hv',hv.2⟩

end OAI.NumberTheory.Langlands.Search

/-!
# Collecting sparks in an arithmetic system
-/

namespace OAI.NumberTheory.Langlands.AR
open Search

variable {V : Type} {n : V → ℝ} {R : AR n} {s : R.Stationary}
  {x : R.C} (B : (v : V) → R.Room s v x)

lemma withBonus :
    WithBonus (fun u => -R.d x u) n (fun v => prismBonus (B v).prism) := by
  apply WithBonus.of_neg (R.d_ne_top x)
  intro u v f a b
  simp only [prismBonus, ← Room.defect_eq_strip]
  exact R.angle_defect ..

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {X : V → Type} [∀ v, Lattice (X v)] [∀ v, Ranked (X v)]
  [∀ v, BT (X v)] [∀ v, RankCC (X v)] {o : ∀ v, X v}
  {P : ∀ v, Prism L (o v)} {D : Degree L} {E : Degree (Sb (R.gen x))}
  {H : Score L → Score (Sb (R.gen x))} {T : ∀ v, X v → B v} {Λ : ℝ}

lemma spark [HeatResults]
    (h : ∀ v, LocalCompartment Λ D E H (n v) (P v) (B v).prism (T v)) :
    Spark H (fun u => -R.d x u) n
      (fun v α err => Heat (P v) α ((Real.sqrt (den L) * Λ) * err)) :=
  ((withBonus B).spark (fun v => (R.n_pos v).le)).mono
    (fun v _ _ _ _ ↦ HeatResults.paid (h v))

end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.Search
open PNT

variable {V G : Type} {n : V → ℝ} {R : AR n} {s : R.Stationary} {B : R.Rooms s}
  {x : R.C} {S : Type} [CompleteLattice S] [Ranked S]
  {H : Score (Sb (R.gen x)) → Score S} {h : S → EReal} {c : ℝ}

lemma Spark.broadcast_of_highway (hflat : R.Flat) (hc : 0 < c)
    (hs : Spark H h n (fun v α e => Heat (B v x).prism α (c * e)))
    {A : G → Set V} (hA : ∀ g k v, v ∈ A g → v ∈ A k → g = k)
    {D : Size V} {r d} (hp : ∀ g, HasPrimeLaw r D ((A g).indicator n) d)
    {k : ℝ} (hk : 0 < k) {old : G → ℝ → Score (Sb (R.gen x))} {out}
    (hh : ∀ g z, Highway B D (A g) k z (old g z) (fun v => out (z + D.L v))) :
    Broadcast H h (k*d) old out := by
  apply hs.broadcast A hA D.L
  intro g z e he a b hab
  exact ((hh g z).fuel hflat (hp g) (mul_pos hc he) hk hab).mono
    (fun _ _ _ hv => ⟨hv.1,hv.2.1,hv.2.2,hv.2.2.symm⟩)

end OAI.NumberTheory.Langlands.Search
