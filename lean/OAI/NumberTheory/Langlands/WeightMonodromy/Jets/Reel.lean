module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Bolt
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Cast
import OAI.NumberTheory.Langlands.BTEnergy

/-!
# Bolt projection

Feed a port limit onto any tile by the literal residue. Larger ports give
consistent projections, with exact rank when the carrying port fits into
the tile. This gives monotone bounds for rank loss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open NumberField EN Thick Filter Topology
open scoped Ac

variable {G : Geo kit} [Mixer] [Control G] [Split G] [Gauge G]

section

variable {X Y Z : plan.rows}

def send (f : Mor X Y) : Em G (plan.label X) → Em G (plan.label Y) :=
  Feed.val tuned (plan.repr f)

lemma send_dual (f : ALab.Approx plan.N (plan.label Y) (plan.label X)) (x) :
    send (G := G) (plan.dual Y X f) x = Feed.val tuned f x :=
  Feed.congr _ _ _ (plan.dual_eq.mp (plan.dual_repr _)) _

lemma send_comp (f : Mor X Y) (g : Mor Y Z) (x) :
    send (G := G) (f ≫ₐ g) x = send g (send f x) := by
  obtain ⟨a,rfl⟩ := plan.dual_surjective _ _ f
  obtain ⟨b,rfl⟩ := plan.dual_surjective _ _ g
  rw [← plan.dual_comp, send_dual, send_dual, send_dual, Feed.comp]

lemma send_id {x} (hx : 0 ≤ x) : send (G := G) (aid X) x = x := by
  rw [← plan.dual_id, send_dual, Feed.id_val _ hx]

lemma send_mono (f : Mor X Y) : Monotone (send (G := G) f) := Feed.mono ..

lemma send_rank {f : Mor X Y} {g : Mor Y X} (e : f ≫ₐ g = aid _)
    {x} (hx : 0 ≤ x) : rk (send (G := G) f x) = rk x := by
  have h : rk (send g (send (G := G) f x)) ≤ rk (send f x) :=
    Feed.rank_le _ _ (Feed.nonneg ..)
  rw [← send_comp, e, send_id hx] at h
  exact le_antisymm (Feed.rank_le _ _ hx) h

lemma send_cap {f : Mor X Y} {g : Mor Y X} (e : g ≫ₐ f = aid _)
    {t : ℝ} (ht : 0 ≤ t) : send f (Em.c G _ t) = Em.c G _ t := by
  apply le_antisymm (Feed.cap _ _ ht le_rfl)
  have h := send_mono f (show send g (Em.c G _ t) ≤ Em.c G _ t from Feed.cap _ _ ht le_rfl)
  rwa [← send_comp, e, send_id ((Em.c_zero ..).ge.trans (Em.c_le_c _ _ ht))] at h

end

namespace Bolt

variable {gs : ℕ → Geo finiteKit} [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    {K K' : GField} (P : Bolt gs K) (L : GeoLimit gs G)
    (p : Nat.Primes) (D : ℝ)

/-- Projection onto tile. -/
def out : Em G (tile K p D).label :=
  Classical.epsilon fun x => ∃ b, P.On b ∧ x = send (residue K p D b) (P.edge L b)

def loss := P.mass - rk (P.out L p D)

variable {P} {Q : Bolt gs K} {a b : Port K} {t u : ℝ}

lemma On.move {c : Port K'} (F : ℕ → 𝓞 K' →+ 𝓞 K)
    (f : (j : ℕ) → c.cell j →+ b.cell j)
    (hf : ∀ j x, f j (c.red j x) = b.red j (F j x))
    (h : P.On b) :
    (P.pull F).edge L c = send (c.move b f) (P.edge L b) := by
  erw [h.edge_pull L F f hf, Port.move, ALab.Plan.exact, send_dual]
  rfl

lemma On.coherent (h : P.On b) (le : ∀ j, a.ideal j ≤ b.ideal j) :
    send (residue K p D a) (P.edge L a) = send (residue K p D b) (P.edge L b) := by
  let f (j) : a.cell j →+ b.cell j :=
    (Ideal.Quotient.factor (le j)).toAddMonoidHom
  have hf : ∀ j x, f j (a.red j x) = b.red j x := fun _ _ => rfl
  have e : P.edge L a = send (a.move b f) (P.edge L b) :=
    h.move L (fun _ => .id _) f hf
  erw [e, ← send_comp, move_residue_one K p D _ _ f hf]

lemma On.out (h : P.On b) :
    P.out L p D = send (residue K p D b) (P.edge L b) := by
  obtain ⟨a,k,e⟩ : ∃ a, P.On a ∧ P.out L p D = send (residue K p D a) (P.edge L a) :=
    Classical.epsilon_spec (p := fun x => ∃ b, P.On b ∧ x = send (residue K p D b) (P.edge L b))
      ⟨_,_,h,rfl⟩
  obtain ⟨_,x,y⟩ := common a b
  rw [e, ← k.coherent L p D x, h.coherent L p D y]

lemma Safe.nonneg (h : P.Safe) : 0 ≤ P.out L p D := by
  obtain ⟨_,k⟩ := h
  rw [k.out]
  exact Feed.nonneg ..

lemma Safe.bound (h : P.Safe) (ht : P.Bound t) : P.out L p D ≤ Em.c _ _ t := by
  obtain ⟨_,k⟩ := h
  rw [k.out]
  exact Feed.cap _ _ ht.nonneg (k.bound L ht)

lemma Safe.mono (h : Q.Safe) (le : ∀ᶠ j in U.f, P j ≤ Q j) :
    P.out L p D ≤ Q.out L p D := by
  obtain ⟨_,k⟩ := h
  rw [k.out, (k.down le).out]
  exact send_mono _ (k.mono L le)

lemma Safe.congr (h : P.Safe) (e : ∀ᶠ j in U.f, P j = Q j) :
    P.out L p D = Q.out L p D :=
  have le := e.mono fun _ x => x.ge
  le_antisymm ((h.down le).mono L p D (e.mono fun _ x => x.le)) (h.mono L p D le)

lemma Safe.out_sup (h : P.Safe) (k : Q.Safe) :
    (P ⊔ Q).out L p D = P.out L p D ⊔ Q.out L p D := by
  obtain ⟨_,x,y⟩ := h.both k
  rw [(x.sup y).out, x.out, y.out, x.edge_sup L y]
  exact Feed.sup ..

lemma Safe.out_drop (h : P.Safe) (hu : 0 ≤ u) :
    (P.drop u).out L p D = 0 ⊔ shift (P.out L p D) (-u) := by
  obtain ⟨_,k⟩ := h
  rw [k.out, (k.drop hu).out, k.edge_drop L hu]
  exact Feed.warm _ _ hu _

lemma Safe.loss_nonneg (h : P.Safe) : 0 ≤ P.loss L p D := by
  obtain ⟨_,k⟩ := h
  rw [loss, k.out, ← k.rank L]
  exact sub_nonneg.mpr (Feed.rank_le _ _ (k.nonneg L))

lemma Safe.loss_mono (h : Q.Safe) (le : ∀ᶠ j in U.f, P j ≤ Q j) :
    P.loss L p D ≤ Q.loss L p D := by
  obtain ⟨_,k⟩ := h
  rw [loss, loss, k.out, ← k.rank L, (k.down le).out, ← (k.down le).rank L]
  exact Feed.loss _ _ (k.mono L le)

lemma On.loss_eq_zero (h : P.On b) (le : b.width ≤ max D 0) : P.loss L p D = 0 := by
  obtain ⟨_,e⟩ := residue_retraction K p D b le
  erw [loss, h.out, ← h.rank L, send_rank e (h.nonneg L), sub_self]


lemma On.loss_bound (h : P.On b) (ht : P.Bound t)
    {e} (he : 0 ≤ e) (hw : b.width ≤ D + e) :
    P.loss L p D ≤ t * (K.d * e) := by
  have nn := ht.nonneg
  rcases le_total b.width (max D 0) with le|le
  · rw [h.loss_eq_zero L p D le]
    positivity
  obtain ⟨_,r⟩ := residue_section K p D b le
  rw [loss, h.out, ← h.rank L]
  refine le_trans (b := rk (Em.c G b.label t) -
      rk (send (residue K p D b) (Em.c G b.label t)))
    (Feed.loss _ _ (h.bound L ht)) ?_
  erw [send_cap r nn]
  change _ - rk (Em.c G (tile K p D).label t) ≤ _
  rw [Em.rk_c, Em.rk_c, Gauge.rate_eq, Gauge.rate_eq,
    Port.rate_eq_width, Port.rate_eq_width, tile_width, ← mul_sub, ← mul_sub]
  gcongr; linarith [le_max_left D 0]

lemma Safe.saved (h : Q.Safe) (le : ∀ᶠ j in U.f, P j ≤ Q j)
    (e : Q.mass ≤ P.mass) :
    P.out L p D = Q.out L p D := by
  refine eq_of_le_of_rk_ge (h.mono L p D le) ?_
  linarith only [show P.mass - rk (P.out L p D) ≤ _ - _ from h.loss_mono L p D le,e]

omit [Gauge G] in
lemma valley {X : ALab kit} (x : Em G X) (t) :
    gap x (Em.c G _ t) = rk (0 ⊔ shift x (-t)) := by
  rw [← Em.shift_origin, gap_shift_right, gap_eq, sup_comm, Em.rk_zero, sub_zero]

lemma Safe.tail (h : P.Safe) (hu : 0 ≤ u) :
    gap (P.out L p D) (Em.c G _ u) = rk ((P.drop u).out L p D) := by
  rw [valley,h.out_drop L p D hu]

/-- Mass is retained. -/
structure Full (P : Bolt gs K) (L : GeoLimit gs G) (p : Nat.Primes) (D : ℝ) : Prop where
  safe : P.Safe
  loss : P.loss L p D = 0

variable {L p D}

lemma Full.down (h : P.Full L p D) (le : ∀ᶠ j in U.f, Q j ≤ P j) : Q.Full L p D where
  safe := h.safe.down le
  loss := le_antisymm ((h.safe.loss_mono L p D le).trans_eq h.loss)
    ((h.safe.down le).loss_nonneg ..)

lemma Full.drop (h : P.Full L p D) (hu : 0 ≤ u) : (P.drop u).Full L p D :=
  h.down (Eventually.of_forall (P.drop_le hu))

omit [∀ j, Control (gs j)] [∀ j, Split (gs j)] in
lemma Full.rank (h : P.Full L p D) : rk (P.out L p D) = P.mass :=
  (sub_eq_zero.mp h.loss).symm

lemma Full.tail (h : P.Full L p D) (hu : 0 ≤ u) :
    gap (P.out L p D) (Em.c G _ u) = (P.drop u).mass :=
  (h.safe.tail L p D hu).trans (h.drop hu).rank

lemma Full.trim (h : P.Full L p D) (hu : 0 ≤ u) :
    rk (P.out L p D ⊓ Em.c G _ u) = P.mass - (P.drop u).mass := by
  rw [← h.tail hu,gap,h.rank]
  ring

open MeasureTheory

lemma Full.sq (h : P.Full L p D) :
    Tendsto (fun j => (P j).sq / temp.D j^2) U.f (𝓝 (dist (P.out L p D) 0 ^ 2)) := by
  obtain ⟨b,r⟩ := h.safe
  suffices dist (P.out L p D) 0 ^ 2 = dist (P.edge L b) 0 ^ 2 by
    rw [this]
    exact r.sq L
  rw [dist_eq_d₂,d₂_sq,sqGap_of_le (h.safe.nonneg L p D),
    dist_eq_d₂,d₂_sq,sqGap_of_le (r.nonneg L)]
  unfold sqGap
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [Em.shift_origin, Em.shift_origin, h.tail (le_of_lt ht),
    valley, ← r.edge_drop L (le_of_lt ht), (r.drop (le_of_lt ht)).rank L]

end Bolt
end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
