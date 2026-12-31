module

public import OAI.NumberTheory.Langlands.Probe.Pure.Unfold
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.DG.Strict.Adjoint
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.PriceRay

/-!
# The pure price and comparison theorem

We change axes and prepend unary blocks, building a pure price
along with the quantitative link, as witnessed by an Unfold.
In particular this is itself a repeated-root construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pure
open _root_.CategoryTheory Limits DG Filter Topology

private lemma stem_iso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} [F.IsEquivalence] {G : C ⥤ E} {H : D ⥤ E} (e : F ⋙ H ≅ G)
    {A X Y} {i : A ⟶ G.obj X} {j : A ⟶ H.obj Y} (a : Stem G i) (b : Stem H j) :
    Nonempty (F.obj X ≅ Y) := by
  obtain ⟨Z,t⟩ : ∃ Z, Nonempty (F.obj Z ≅ Y) := ⟨_,⟨F.objObjPreimageIso Y⟩⟩
  obtain ⟨t⟩ := t
  let k : A ⟶ (F ⋙ H).obj Z := j ≫ H.map t.inv
  have s : Stem H k := b.of_iso (.refl _) t.symm (by rw [Iso.refl_hom,Category.id_comp]; rfl)
  have s' : Stem G (k ≫ e.hom.app Z) := by
    intro W
    have c : Function.Bijective (fun f : A ⟶ (F ⋙ H).obj W => f ≫ e.hom.app W) :=
      ⟨fun _ _ => (cancel_mono _).mp,
        fun g => ⟨g ≫ e.inv.app W, by simp⟩⟩
    have d : Function.Bijective (fun f : Z ⟶ W => k ≫ (F ⋙ H).map f) :=
      (s (F.obj W)).comp ⟨F.map_injective,F.map_surjective⟩
    simpa only [Function.comp_def,Category.assoc,e.hom.naturality] using c.comp d
  obtain ⟨u,_⟩ := a.unique s'
  exact ⟨F.mapIso u ≪≫ t⟩

lemma Pay.pull {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}
    {F : E ⥤ D} {A X Y c b} (p : Pay P A Q Y c b) (s : R.Display Q F)
    (t : Nonempty (F.obj X ≅ Y)) : Pay P A R X c b where
  low h := s.low_iff.mp (Q.low_iso (p.low h) t.some.symm)
  high h := s.high_iff.mp (Q.high_iso (p.high h) t.some.symm)
  Z := by rw [← s.charge,Q.Z_iso t.some,p.Z]

lemma Pay.trans {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}
    {X Y Z c b c' b'} (p : Pay P X Q Y c b) (q : Pay Q Y R Z c' b') :
    Pay P X R Z (c'+c) (b'*b) where
  low h := by rw [add_comm,← sub_sub]; exact q.low (p.low h)
  high h := by rw [add_comm,← sub_sub]; exact q.high (p.high h)
  Z := by rw [q.Z,p.Z,mul_assoc]

variable [ForecastAPI] {ι κ : Type} [Fintype ι] {T : DGCat.{0}} [Stable T]

def Shadow (d : ι → ℕ) (P : Tick T.triCat) : Prop :=
  ∃ W : Times ι (cat ℤ d T),
    Unfold (dim d) (me d P) W ∧
    ∀ z ∈ upper, Day d P.val z (W z).val

variable [Price.RelationAPI] {P : Tick T.triCat} {d : ι → ℕ}

set_option backward.isDefEq.lazyProjDelta false in
lemma shadow_pull {A : DGCat.{0}} [Stable A] (F : Strict (cat ℤ d T) A)
    [F.h.IsEquivalence] (j : κ → ι)
    {V W : Times κ A} (u : Unfold (dim d) V W)
    {Γ r} (h : Forecast d Γ P.val (fun z => (V (z ∘ j)).val) r)
    (corner : ∀ y, Nonempty (F.h ⋙ Γ y ≅ tests ℤ d T y))
    (pay : ∀ z ∈ upper, ∀ y B, ∃ Y, (∃ i : B ⟶ (Γ y).obj Y, Stem (Γ y) i) ∧
      Pay P.val B (W (z ∘ j)).val Y (left d z (realInt y)) (gold d z y)) :
    Shadow d P := by
  have lift (z : ι → ℂ) :
      ∃ Q : Tick (D d T), Q.val.Display (W (z ∘ j)).val F.h := by
    have s := ((W (z ∘ j)).val.restricts_equivalence F.exact).display
    exact ⟨⟨_,s.complete (W _).property⟩,s⟩
  choose X w using lift
  have v : Stitch (tests ℤ d T) Γ P.val P.val F.h := fun y Y =>
    .of_iso ⟨((corner y).some.app Y).symm⟩
  refine ⟨X,u.pull j F.enh ?_ ?_,?_⟩
  · rw [F.enh_h]
    exact fun z hz => v.display_strict (meshForecast d P).survey h hz
  · rw [F.enh_h]
    exact fun z _ => w z
  · intro z hz y B L i o
    obtain ⟨Y,⟨k,s⟩,q⟩ := pay z hz y B
    exact q.pull (w z) (stem_iso (corner y).some o s)

variable [OrchidAPI.{0}]

omit [Price.RelationAPI] in
lemma Shadow.empty [IsEmpty ι] : Shadow d P := by
  obtain rfl : d = units ι := Subsingleton.elim ..
  have h := meshForecast (units ι) P
  refine ⟨me _ P,?_,fun z hz => ?_⟩
  · rw [show dim (units ι) = 0 by simp [dim]]
    exact Unfold.zero h.toBanner
  · have g := units_day h hz
    rw [show z + 1 = z from Subsingleton.elim ..] at g
    exact g

lemma Shadow.relabel [Fintype κ] {e : κ → ℕ} (g : Relabel d e)
    (s : Shadow e P) : Shadow d P := by
  obtain ⟨W,u,w⟩ := s
  rw [show dim e = dim d by
    unfold dim; rw [← g.e.sum_comp d]; simp_rw [g.dim]] at u
  have := g.symm.equivalence (G := ℤ) T
  refine shadow_pull (g.symm.res T) g.e u (g.forecast (meshForecast e P)) ?_ ?_
  · intro y
    change Nonempty ((g.symm.res T).h ⋙ eval ℤ e T (g.level y) ≅ _)
    rw [Relabel.eval_res,show g.symm.level (g.level y) = y by ext; simp [Relabel.symm]]
    exact ⟨Iso.refl _⟩
  · intro z hz y B
    obtain ⟨Y,i,o⟩ := (garden e T).some (g.level y) B
    refine ⟨Y,⟨i,o⟩,?_⟩
    have wage : gold d z y = gold e (g.level z) (g.level y) := by
      unfold gold; rw [← g.e.prod_comp]; simp [g.dim]
    rw [g.left_eq,wage]
    exact w (g.level z) (fun _ => hz _) o

variable [CurryAPI.{0}] [Price.DiagPeakAPI] [RectangleAPI.{0}] [Root.SeedAPI] [Root.PusherAPI]

lemma Shadow.cons (s : Shadow d P) (n) : Shadow (Sum.elim (one n) d) P := by
  obtain ⟨W,u,w⟩ := s
  obtain ⟨W',u',w'⟩ := u.plus n
  rw [show n + dim d = dim (Sum.elim (one n) d) by
    simp [dim,Fintype.sum_sum_type,one]] at u'
  let c := axisCurry ℤ (one n) d T
  have := c.equiv
  refine shadow_pull c.cur id u'
    ((meshForecast d P).stack (fun z => meshForecast (one n) (me d P z))) ?_ ?_
  · intro y
    have h := c.corner (y ∘ Sum.inl) (y ∘ Sum.inr)
    rw [show Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y from
      funext (by rintro (_|_) <;> rfl)] at h
    exact h
  · intro z hz y B
    obtain ⟨X,i,o⟩ := (garden d T).some (y ∘ Sum.inr) B
    obtain ⟨Y,k,p⟩ := (garden (one n) (cat ℤ d T)).some (y ∘ Sum.inl) X
    refine ⟨Y,⟨_,Stem.comp _ p o⟩,?_⟩
    have wage : gold (Sum.elim (one n) d) z y =
        gold (one n) (z ∘ Sum.inl) (y ∘ Sum.inl) * gold d (z ∘ Sum.inr) (y ∘ Sum.inr) :=
      Fintype.prod_sum_type _
    rw [left_sum,wage]
    exact (w _ (fun _ => hz _) o).trans (w' z hz p)

theorem shadow (d : ι → ℕ) (P : Tick T.triCat) : Shadow d P :=
  axes_induction (fun _ _ d => Shadow d P) Shadow.empty
    Shadow.cons Shadow.relabel ι d

theorem calendar (d : ι → ℕ) (P : Price T.triCat) (pc : P.Complete) :
    ∃ W, Calendar d P W := by
  obtain ⟨W,u,w⟩ := shadow d ⟨P,pc⟩
  exact ⟨_,fun z => (W z).property,u.continuousOn,fun hz => w _ hz⟩

theorem compare [Price.Brody]
    {W} (h : Calendar d P.val W)
    {z} (hz : z ∈ upper) {M} (b : ∀ i, (z i).im⁻¹ ≤ M) :
    (meshPrice d P z).Close (W z) (buffer (dim d) * M) := by
  obtain ⟨V,u,v⟩ := shadow d P
  have g : Calendar d P.val (fun z => (V z).val) :=
    ⟨fun z => (V z).property,u.continuousOn,fun hw => v _ hw⟩
  rw [h.unique g hz]
  exact u.close hz b

end OAI.NumberTheory.Langlands.Probe.Pure

/-!
# The line price display explicitly
-/

namespace OAI.NumberTheory.Langlands.Probe.Pure
open _root_.CategoryTheory DG

variable {ι : Type} [Fintype ι] (d : ι → ℕ) {T : DGCat.{0}} [Stable T]

def weight (z : ι → ℂ) (y : ι → ℤ) : ℝ :=
  ∏ i, ‖(y i : ℂ) + z i‖ ^ d i / ((d i).factorial : ℝ)

lemma weight_pos {z} (hz : z ∈ upper) (y) : 0 < weight d z y := by
  refine Finset.prod_pos fun i _ => ?_
  have h : (y i : ℂ) + z i ≠ 0 := fun e =>
    (hz i).ne' (by simpa using congrArg Complex.im e)
  have := Nat.factorial_pos (d i)
  positivity

lemma weight_ray (z y) :
    weight d z y * ray (-left d z (realInt y)) = gold d z y := by
  have sum (f : ι → ℝ) (s : Finset ι) : ray (∑ i ∈ s, f i) = ∏ i ∈ s, ray (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,ray_add,ih]
  have multiple (a : ℝ) (n : ℕ) : ray (n * a) = ray a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,ray_add,ih,pow_succ]
  unfold weight left gold
  rw [← Finset.sum_neg_distrib,sum,Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← mul_neg,neg_sub,multiple,Complex.ofReal_div,Complex.ofReal_pow,
    div_mul_eq_mul_div, ← mul_pow,Complex.ofReal_natCast]
  congr 2
  rw [ray_sub,ray_one,div_neg,div_one,mul_neg]
  unfold ray angle realInt
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Complex.ofReal_intCast, Complex.norm_mul_exp_arg_mul_I]
  ring

lemma line_exists [OrchidAPI.{0}] (T : DGCat.{0}) [Stable T] (y : ι → ℤ) :
    ∃ L : Enh T (cat ℤ d T), Nonempty (L.h ⊣ see y) := by
  choose Y i o using (garden d T).some y
  obtain ⟨F,⟨a⟩⟩ : ∃ F, Nonempty (F ⊣ (see y : (cat ℤ d T).Obj ⥤ _)) := by
    refine ⟨_,⟨Adjunction.adjunctionOfEquivLeft (F_obj := Y)
      (fun X Z => Equiv.ofBijective _ (o X Z)) ?_⟩⟩
    intro X Z Z' g h
    change i X ≫ (see y).map (h ≫ g) = (i X ≫ (see y).map h) ≫ _
    rw [Functor.map_comp,Category.assoc]
  obtain ⟨L,_,e,_⟩ := (vert T (corner d y)).lift_left a T.eta
  refine ⟨L,?_⟩
  rw [e,DGCat.eta_h]
  exact ⟨a⟩

variable {d}

lemma Calendar.line_display {P : Price T.triCat} {W} (h : Calendar d P W)
    {z} (hz : z ∈ upper) {y} {L : Enh T (cat ℤ d T)} (a : L.h ⊣ see y) :
    (P.scale (weight d z y) (-left d z (realInt y))).Display (W z) L.h := by
  have pay (A) : Pay P A (W z) (L.h.obj A) (left d z (realInt y)) (gold d z y) := by
    apply h.day hz (η := a.unit.app A)
    intro Y
    exact (congrArg Function.Bijective (funext (a.homEquiv_unit A Y))).mp
      (a.homEquiv A Y).bijective
  refine ⟨L.exact,?_,?_,?_⟩
  · intro A
    rw [P.scale_Z (weight_pos d hz y),weight_ray,(pay A).Z]
  · intro p A l
    rw [P.scale_high,sub_neg_eq_add] at l
    simpa using (pay A).high l
  · intro p A l
    rw [P.scale_low,sub_neg_eq_add] at l
    simpa using (pay A).low l

end OAI.NumberTheory.Langlands.Probe.Pure
