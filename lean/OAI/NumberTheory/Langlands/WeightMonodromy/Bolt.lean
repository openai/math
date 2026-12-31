module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Projector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Feed
public import OAI.NumberTheory.Langlands.EN.GeoUL.EmitSort
public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoSound

/-!
# Thickness limits of echoes

Put finite echoes in large enough ports and ultralimit there. The resulting
emitter projects onto any tile. First build the port limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN Filter Topology

namespace Feed

open ALab Lab

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}
  {Gs : (i : I) → Geo (F.K i)} {G : Geo K} {A B : ALab K} {L : GeoUL E s Gs G}
  {c : E.AddCursor A} {d : E.AddCursor B}
  [UltraResults] [EmErrorTheorem] [SortTheorem]
  [Control G] [Split G] [∀ i, Control (Gs i)] [∀ i, Split (Gs i)]

/-- Thickness ultralimit preserves feeding additive maps.
The graph construction can be completed to a join by adding a pad. -/
lemma lift {ys y} (hy : L.EmRep d ys y)
    {M : Nulls K} (r : RatesOK G M)
    (f : Approx M A B) (fs : (i : I) → (c.seq i).Hom (d.seq i))
    (hf : c.cursor.Reps d.cursor f.toMap (fun i => (fs i).toMap))
    {t : ℝ} (ht : 0 ≤ t)
    (cap : ∀ᶠ i in F.U.f, 0 ≤ ys i ∧ ys i ≤ Em.c _ _ (t * s.T i)) :
    L.EmRep c (fun i => Feed.exactVal (fs i) (ys i)) (Feed.val r f y) := by
  obtain ⟨x,hx,-⟩ := L.exists_em c (fun i => exactVal (fs i) (ys i)) ht <|
    cap.mono fun i h => ⟨by rw [zero_mul, Em.c_zero]; exact nonneg ..,
      Feed.cap _ _ (mul_nonneg ht (s.T_pos i).le) h.2⟩
  have z : L.EmRep c (fun i => Em.c _ _ 0) (Em.c _ _ 0) := by
    simpa using L.em_zero c
  have k := d.reps_shear (d := c.cursor) f.toMap (fun i => (fs i).toMap) hf
  have g : L.EmRep (c.prod d) (fun i => graph ok (.exact _ (fs i)) (ys i)) (graph r f y) := by
    refine ⟨?_,0,t,cap.mono fun i h => ?_⟩
    · refine ((z.pair hy).state.pushAt (c.prod d).cursor (shear B f.toMap).symm
        (fun i => (shear _ (fs i).toMap).symm) ?_)
      intro v
      apply (shear B f.toMap).injective
      rw [Gate.apply_symm_apply, k]
      simp
    · rw [zero_mul]
      have p := mul_nonneg ht (s.T_pos i).le
      exact (Em.caps_iff ..).mpr ⟨p, (Em.c_zero ..).le.trans (graph_nonneg _ _ h.1),
        graph_cap _ _ p h.2⟩
  have D := L.em_c d (s.tendsto_T t)
  have eq := (g.sup (z.pair D)).unique ((hx.pair D).congr (cap.mono fun i h => (pad _ _ h.2).symm))
  rw [pad _ _ (hy.le D (cap.mono fun _ h => h.2))] at eq
  have : val r f y = x := dist_eq_zero.mp (sq_eq_zero_iff.mp (by
    simpa only [Em.dist_pair_sq, dist_self, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using (show dist ((val r f y).pair (Em.c G B t)) (x.pair (Em.c G B t)) ^ 2 = 0 by
      rw [eq]; simp)))
  exact this.symm ▸ hx

end Feed


open NumberField Thick

namespace Jets

/-- Rates in the thickness geometry. -/
class Gauge (G : Geo kit) : Prop where
  rate_eq (A) : rate G A = scale.rate A

lemma tuned {G : Geo kit} [Gauge G] : RatesOK G plan.N :=
  fun _ h => (Gauge.rate_eq _).trans h

/-- Emitter infrastructure. -/
class Mixer : Prop extends EmErrorTheorem, UltraResults, SortTheorem

variable {gs : ℕ → Geo finiteKit} {K : GField} {G : Geo kit}

lemma common (a b : Port K) :
    ∃ c : Port K, (∀ j, c.ideal j ≤ a.ideal j) ∧ (∀ j, c.ideal j ≤ b.ideal j) := by
  refine ⟨⟨fun j => a.ideal j ⊓ b.ideal j, fun j => ?_, ?_⟩,fun _ => inf_le_left,fun _ => inf_le_right⟩
  · exact ne_bot_of_le_ne_bot (mul_ne_zero (a.properSize j) (b.properSize j)) Ideal.mul_le_inf
  apply (a.regular.prod (Y := b.cell) b.regular).mono
  refine Eventually.of_forall fun j => ?_
  let f := (a.red j).prod (b.red j)
  have k : RingHom.ker f = a.ideal j ⊓ b.ideal j := by
    ext
    simp [f,Port.red,RingHom.mem_ker,Prod.ext_iff, Ideal.Quotient.eq_zero_iff_mem]
  rw [← k]
  exact logCard_le_of_injective (Subtype.val_injective.comp (RingHom.quotientKerEquivRange f).injective)

/-- Finite echoes in a sequence. -/
abbrev Bolt (gs : ℕ → Geo finiteKit) (K : GField) :=
  ∀ j, Echo (gs j) (𝓞 K)

namespace Bolt

variable (P : Bolt gs K) (L : GeoLimit gs G)

def Bound (t : ℝ) := ∀ᶠ j in U.f, (P j).Bound (t * N j)

/-- Carried on a port. -/
structure On (b : Port K) : Prop where
  fits : ∀ᶠ j in U.f, (P j).Fits (b.red j).toAddMonoidHom
  safe : ∃ t, P.Bound t

def Safe := ∃ b, P.On b

abbrev view (b : Port K) (j : ℕ) : Em (gs j) (b.seq j) :=
  (P j).view (b.red j).toAddMonoidHom

/-- Port limit on any carrying port. -/
def edge (b : Port K) : Em G b.label :=
  Classical.epsilon (L.EmRep b.rep.addCursor (P.view b))

def mass := limUnder U.f fun j => (P j).len / N j^2

def drop (u : ℝ) : Bolt gs K := fun j => (P j).drop (u * N j)

variable {P} {Q : Bolt gs K} {a b : Port K} {t u : ℝ}

lemma On.isSafe (h : P.On b) : P.Safe := ⟨_,h⟩

lemma Bound.nonneg (h : P.Bound t) : 0 ≤ t :=
  let ⟨j,hj⟩ := h.exists
  nonneg_of_mul_nonneg_left hj.1 (N_pos j)

attribute [local instance] Echo.sound

set_option linter.unusedSectionVars false

variable [Mixer] [∀ j, Control (gs j)] [∀ j, Split (gs j)]
  [Control G] [Split G]

lemma On.down (h : P.On b) (le : ∀ᶠ j in U.f, Q j ≤ P j) : Q.On b where
  fits := h.fits.mp (le.mono fun _ l f => f.down l)
  safe :=
    let ⟨_,k⟩ := h.safe
    ⟨_,k.mp (le.mono fun _ l h => h.mono l)⟩

lemma Safe.down (h : P.Safe) (le : ∀ᶠ j in U.f, Q j ≤ P j) : Q.Safe :=
  let ⟨_,k⟩ := h; (k.down le).isSafe

lemma On.up (h : P.On b) (ha : ∀ j, a.ideal j ≤ b.ideal j) : P.On a where
  safe := h.safe
  fits := h.fits.mono fun j f => f.up (a.surjective_red j) fun _ x =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (ha j (Ideal.Quotient.eq_zero_iff_mem.mp x))

lemma Safe.both (h : P.Safe) (k : Q.Safe) : ∃ b, P.On b ∧ Q.On b :=
  let ⟨a,x⟩ := h
  let ⟨b,y⟩ := k
  let ⟨_,c,d⟩ := common a b
  ⟨_, x.up c, y.up d⟩

lemma On.sup (h : P.On b) (k : Q.On b) : (P ⊔ Q).On b where
  fits := (h.fits.and k.fits).mono fun _ x => x.1.sup x.2
  safe :=
    let ⟨x,r⟩ := h.safe
    let ⟨y,s⟩ := k.safe
    ⟨max x y,(r.and s).mono fun j p =>
      (p.1.up (mul_le_mul_of_nonneg_right (le_max_left ..) (N_pos j).le)).sup
        (p.2.up (mul_le_mul_of_nonneg_right (le_max_right ..) (N_pos j).le))⟩

lemma Safe.sup (h : P.Safe) (k : Q.Safe) : (P ⊔ Q).Safe :=
  let ⟨_,x,y⟩ := h.both k
  (x.sup y).isSafe

lemma drop_le (P : Bolt gs K) (hu : 0 ≤ u) : P.drop u ≤ P :=
  fun j => (Echo.facts _).drop_le (mul_nonneg hu (N_pos j).le)

lemma On.drop (h : P.On b) (hu : 0 ≤ u) : (P.drop u).On b :=
  h.down (Eventually.of_forall (P.drop_le hu))

lemma On.cap (h : P.On b) (ht : P.Bound t) :
    ∀ᶠ j in U.f, 0 ≤ P.view b j ∧ P.view b j ≤ Em.c _ _ (t * N j) :=
  (h.fits.and ht).mono fun _ x => ⟨x.1.rep.nonneg, (x.1.rep.bound_test x.2.1).mp x.2⟩

lemma On.rep (h : P.On b) :
    L.EmRep b.rep.addCursor (P.view b) (P.edge L b) := by
  apply Classical.epsilon_spec
  obtain ⟨t,k⟩ := h.safe
  exact (L.exists_em _ _ k.nonneg (by simpa using! h.cap k)).imp fun _ => And.left

lemma On.nonneg (h : P.On b) : 0 ≤ P.edge L b :=
  (L.em_zero _).le (h.rep L) (h.fits.mono fun _ f => f.rep.nonneg)

lemma On.bound (h : P.On b) (ht : P.Bound t) : P.edge L b ≤ Em.c _ _ t :=
  (h.rep L).le (L.em_c _ (temp.tendsto_T t)) ((h.cap ht).mono fun _ => And.right)

lemma On.mono (h : Q.On b) (le : ∀ᶠ j in U.f, P j ≤ Q j) :
    P.edge L b ≤ Q.edge L b :=
  ((h.down le).rep L).le (h.rep L) ((le.and h.fits).mono fun _ x =>
    (Echo.le_iff (x.2.down x.1).rep x.2.rep).mp x.1)

lemma On.edge_sup (h : P.On b) (k : Q.On b) :
    (P ⊔ Q).edge L b = P.edge L b ⊔ Q.edge L b :=
  ((h.sup k).rep L).unique (((h.rep L).sup (k.rep L)).congr (
    (h.fits.and k.fits).mono fun _ x => (x.1.rep.sup x.2.rep).details.view_eq.symm))

lemma On.edge_drop (h : P.On b) (hu : 0 ≤ u) :
    (P.drop u).edge L b = 0 ⊔ shift (P.edge L b) (-u) := by
  have n : Tendsto (fun j => -(u*N j) / temp.T j) U.f (𝓝 (-u)) := by
    simp only [neg_div]; exact (temp.tendsto_T u).neg
  refine ((h.drop hu).rep L).unique (((L.em_zero _).sup ((h.rep L).shift n)).congr ?_)
  exact h.fits.mono fun j f => (f.rep.drop (mul_nonneg hu (N_pos j).le)).details.view_eq.symm

lemma On.tendsto (h : P.On b) :
    Tendsto (fun j => (P j).len / N j^2) U.f (𝓝 (rk (P.edge L b))) :=
  (h.rep L).rk.congr' (h.fits.mono fun _ f =>
    congrArg₂ _ f.rep.size.1 (sq _).symm)

lemma On.rank (h : P.On b) : rk (P.edge L b) = P.mass :=
  (h.tendsto L).limUnder_eq.symm

include L in
lemma Safe.tendsto (h : P.Safe) :
    Tendsto (fun j => (P j).len / N j^2) U.f (𝓝 P.mass) := by
  obtain ⟨_,r⟩ := h; rw [← r.rank L]; exact r.tendsto L

lemma On.sq (h : P.On b) :
    Tendsto (fun j => (P j).sq / temp.D j^2) U.f (𝓝 (dist (P.edge L b) 0 ^ 2)) :=
  (((h.rep L).dist (L.em_zero _)).pow 2).congr' (h.fits.mono fun _ f =>
    (div_pow ..).trans (congrArg₂ _ f.rep.size.2 rfl))

variable {K' : GField}
variable (F : ℕ → 𝓞 K' →+ 𝓞 K)

def pull (P : Bolt gs K) (F : ℕ → 𝓞 K' →+ 𝓞 K) : Bolt gs K' :=
  fun j => (P j).pull (F j)

variable {c : Port K'}
    (f : (j : ℕ) → c.cell j →+ b.cell j)
    (hf : ∀ j x, f j (c.red j x) = b.red j (F j x))

include hf

lemma On.pull_rep (h : P.On b) :
    ∀ᶠ j in U.f, (P.pull F j).Rep (c.red j).toAddMonoidHom
      (Feed.exactVal (Echo.labHom (f j)) (P.view b j)) :=
  h.fits.mono fun j r =>
    r.rep.pull_feed _ (c.surjective_red j) (AddMonoidHom.ext (hf j))

lemma On.pull (h : P.On b) : (P.pull F).On c where
  fits := (h.pull_rep F f hf).mono fun _ r => r.fits
  safe :=
    let ⟨_,k⟩ := h.safe
    ⟨_,k.mono fun _ r => r.pull _⟩

lemma On.edge_pull [Gauge G] (h : P.On b) :
    (P.pull F).edge L c =
      Feed.val tuned (.exact _ (c.rep.hom b.rep f)) (P.edge L b) :=
  let ⟨_,k⟩ := h.safe
  ((h.pull F f hf).rep L).unique
    ((Feed.lift (c := c.rep.addCursor) (h.rep L) tuned (.exact _ (c.rep.hom b.rep f))
      (fun j => Echo.labHom (f j)) (c.rep.reps_hom b.rep f) k.nonneg (h.cap k)).congr
      ((h.pull_rep F f hf).mono fun _ r => r.details.view_eq.symm))

end Bolt
end Jets
end OAI.NumberTheory.Langlands.WeightMonodromy
