module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreStair
public import OAI.NumberTheory.Transcendence.MixedTate.MT.BettiTensor
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Slant
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full
import OAI.NumberTheory.Transcendence.MixedTate.DA.POne

/-!
# The beacon

Construct TW(n) → L(P) detecting the n'th power, and use DAK.Slant.
TW(n) here is Tpow n (Tate homology in degree 2n).

`Beacon.pair` and `advance` iterate ordinary Segre embeddings; starting
from the summand T in the projective line this gives a map TW(n) to
projective space on which the n'th power of the hyperplane class pulls
back nontrivially. `beacon` gives the line test L over that projective
space; the top operation for k copies of the line (plus any number
of trivial summands) pulls back as multichoose(k,n) times a fixed
nonzero vector on TW(n).

`factor_class` now applies the K certificate, using moment identities
(multichoose(k,n) has nonzero linear coefficient). It gives a square from
the class ξ to S → D (bundle cells), with the right vertical TW(n) → D
detecting the top operation on D. Here S ranges over bundle cells
on constant ground Y, with a bound on cell degrees.

Finally `agree_twist` deduces agreement of gauges on Cone ξ from a
detection hypothesis on such S. Indeed go to the cone of S → D and
use the invariant lift from PBF.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry MonoidalCategory DAgm

variable {k : Type} [Field k] (s : k →+* ℂ)

abbrev mot (A : Cell (SmFT k)) : DAgm k := (Q k).obj A

abbrev TW (k : Type) [Field k] (n : ℕ) := mot (Tpow k n)

variable (α β : Type) [Finite α] [Finite β]

namespace Beacon

lemma pOne_inj [BettiDescent] :
    ∃ f : mot (T k) ⟶ mot (smP k (Fin 2)), Function.Injective (pullB s ℂ 2 f) := by
  obtain ⟨f,g,_,eq⟩ := pOne_split k
  refine ⟨f, Function.LeftInverse.injective (g := pullB s ℂ 2 g) ?_⟩
  intro x
  rw [eq_sub_iff_add_eq, Cell.singleMap_comp, Functor.map_comp] at eq
  have h := congrArg (fun p => pullB s ℂ 2 p x) eq
  rw [pullB_add, LinearMap.add_apply, pullB_comp_apply, pullB_comp_apply,
    pullB_id, LinearMap.id_apply] at h
  have z : pullB s ℂ 2 ((Q k).map (Cell.singleMap (SmFT.pInfty k))) x = 0 :=
    (pureB_unit s ℂ _ (by decide : (2:ℤ) ≠ 0)).allEq _ _
  rwa [z, map_zero, add_zero] at h

abbrev strip (k : Type) [Field k] (α : Type) [Finite α] :
    (mot (smP k α)).stripped ≅ PS k α :=
  Cell.mapSingleIso (SmFT.forget k) _

abbrev stripH (i) := (mot (smP k α)).stripB s ℂ i (strip k α)

variable {s}

lemma fixLine [BettiDescent] [Cell.HBFinite] (g : Gauge s) (hg : g.chi = 1) : FixLine g := by
  obtain ⟨f, inj⟩ := pOne_inj s
  intro x
  obtain ⟨x,rfl⟩ := (stripH s (Fin 2) 2).surjective x
  rw [← stripB_actB g.toBaseGauge]
  congr 1
  apply inj
  rw [← actB_pullB, (basedBT s).act, hg, one_pow, one_smul]

def cls (p : HP s) (α : Type) [Finite α] (i) : (mot (smP k α)).HB s ℂ i :=
  (stripH s α i).symm (p.hp α i)

lemma strip_cls (p : HP s) (i) : stripH s α i (cls p α i) = p.hp α i :=
  LinearEquiv.apply_symm_apply ..

variable (s)

lemma transfer [BettiDescent] (M N : DAgm k) {X Y : Cell (SchFT k)}
    (e : M.stripped ≅ X) (d : N.stripped ≅ Y) (f : X ⟶ Y) :
    ∃ g : M ⟶ N, ∀ i x,
      M.stripB s ℂ i e (pullB s ℂ i g x) = res s i f (N.stripB s ℂ i d x) := by
  obtain ⟨g,hg⟩ := Cell.mapMap_surjective (SmFT.forget k) (A := M.cell) (B := N.cell)
    (e.hom ≫ f ≫ d.inv)
  exact ⟨(Q k).map g, fun i x =>
    stripB_pullB s ℂ i g f e d (by rw [hg]; simp) x⟩

abbrev strip2 {M N : DAgm k} {X Y : Cell (SchFT k)} (e : M.stripped ≅ X)
    (d : N.stripped ≅ Y) : (M ⊗ N).stripped ≅ X ⊗ Y :=
  (Cell.mapMu (SmFT.forget k) M.cell N.cell).symm ≪≫ (e ⊗ᵢ d)

lemma strip2_cross {M N : DAgm k} {X Y : Cell (SchFT k)} (e : M.stripped ≅ X)
    (d : N.stripped ≅ Y) {i j n : ℤ} (w : i+j=n) (x y) :
    (M ⊗ N).stripB s ℂ n (strip2 e d) (crossB s ℂ w x y) =
      cross s w (M.stripB s ℂ i e x) (N.stripB s ℂ j d y) := by
  change res s n ((e.inv ⊗ₘ d.inv) ≫ _) _ = _
  rw [res_comp]
  change res s n _ (M.stripTensorB N s ℂ n (crossB s ℂ w x y)) = _
  rw [stripTensorB_crossB]
  exact res_cross s _ _ w _ _

variable {s} [BettiDescent] (p : HP s)

lemma pass (e : α ↪ β) :
    ∃ f : mot (smP k α) ⟶ mot (smP k β), ∀ i, pullB s ℂ i f (cls p β i) = cls p α i := by
  obtain ⟨f,hf⟩ := transfer s _ _ (strip k α) (strip k β) (PSMap k e)
  refine ⟨f, fun i => (stripH s α i).injective ?_⟩
  rw [strip_cls, hf, strip_cls, p.natural]

variable [Cell.KunB]

lemma pair [Nonempty α] [Nonempty β] (j r : ℕ) (hr : r = Nat.card β) :
    ∃ f : mot (smP k α) ⊗ mot (smP k β) ⟶ mot (smP k (α × β)),
      pullB s ℂ (2*j) f (cls p (α × β) (2*j)) =
        ∑ a : Fin r, crossB s ℂ (sub_add_cancel (2*j : ℤ) (2*a.val))
          ((j.choose a.val : ℂ) • cls p α _) (cls p β _) := by
  let e := strip2 (strip k α) (strip k β)
  obtain ⟨f,hf⟩ := transfer s _ _ e (strip k (α × β)) (sgMap k α β)
  refine ⟨f, (stripB _ s ℂ _ e).injective ?_⟩
  rw [hf, strip_cls, p.sgMap_hp α β j hr, p.kun_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [strip2_cross, map_smul (stripB ..), strip_cls, strip_cls, HP.withHP_apply]

omit [Cell.KunB] in
lemma seed :
    ∃ f : mot (T k) ⟶ mot (smP k (Fin 2)), pullB s ℂ 2 f (cls p (Fin 2) 2) ≠ 0 := by
  obtain ⟨f,hf⟩ := pOne_inj s
  refine ⟨f, fun e => (p.ne (Fin 2) 2).mpr ?_ ?_⟩
  · norm_num [Slot]
  · rw [← strip_cls, hf (e.trans (map_zero (pullB s ℂ 2 f)).symm), map_zero]

open PTower

omit [Cell.KunB] in
lemma pull_ne {M N : DAgm k} (e : M ≅ N) (i) {x : N.HB s ℂ i} (h : x ≠ 0) :
    pullB s ℂ i e.hom x ≠ 0 :=
  (map_ne_zero_iff _ (pullBIso s ℂ i e).injective).mpr h

lemma advance [Nonempty α] (n : ℕ) (f : TW k n ⟶ mot (smP k α))
    (hf : pullB s ℂ (2*n) f (cls p α _) ≠ 0) :
    ∃ d : TW k (n+1) ⟶ mot (smP k (α × Fin 2)),
      pullB s ℂ (2*(n+1 : ℕ)) d (cls p _ _) ≠ 0 := by
  obtain ⟨g,hg⟩ := seed p
  obtain ⟨a,ha⟩ := pair α (Fin 2) p (n+1) 2 (by simp)
  refine ⟨(β_ _ _).hom ≫ (f ⊗ₘ g) ≫ a, ?_⟩
  rw [pullB_comp_apply]
  apply pull_ne
  rw [pullB_comp_apply, ha, Fin.sum_univ_two, map_add, pullB_crossB, pullB_crossB]
  have z : pullB s ℂ (2*(0:Fin 2).val) g (cls p (Fin 2) _) = 0 :=
    ((basedBT s).pure ℂ _ (by decide)).allEq _ _
  rw [z, map_zero, zero_add, ne_eq, crossB_eq_zero, not_or]
  refine ⟨?_, hg⟩
  rw [map_smul, Fin.val_one, Nat.choose_one_right]
  refine smul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) ?_
  rwa [show (2:ℤ)*↑(n+1 : ℕ)-2*↑(1:ℕ) = 2*n by omega]

lemma target (n : ℕ) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (f : TW k n ⟶ mot (smP k (Index m))),
      pullB s ℂ (2*n) f (cls p _ _) ≠ 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨f,hf⟩ := seed p
    refine ⟨1, (ρ_ _).hom ≫ f, ?_⟩
    rw [pullB_comp_apply]
    exact pull_ne _ _ hf
  | succ n _ ih =>
    obtain ⟨m,f,hf⟩ := ih
    obtain ⟨d,hd⟩ := advance _ p n f hf
    obtain ⟨g,hg⟩ := pass _ _ p
      ((Fintype.equivFin (Index m × Fin 2)).toEmbedding.trans Fin.castSuccEmb)
    refine ⟨_, d ≫ g, ?_⟩
    rwa [pullB_comp_apply, hg]

end Beacon

lemma read_mot [BettiDescent] {A B : Cell (SmFT k)} (f : A ⟶ B) (i) (x) :
    pullB s ℂ i ((Q k).map f) x = res s i (unsmMap f) x :=
  LinearMap.congr_fun (pullB_Q s ℂ i f) x

lemma realizes [BettiDescent] : Realizes s := by
  intro A B f hf i
  change Function.Bijective (Cell.pullB _ _ _ (Cell.mapMap (SmFT.forget k) f))
  rw [← pullB_Q]
  exact (pullBIso s ℂ i (asIso ((Q k).map f))).bijective

abbrev Aug (A : Cell (SmFT k)) := A ⟶ Cell.single (SmFT.base k)

def uValue : (mot (Cell.single (SmFT.base k))).HB s ℂ 0 :=
  (stripSingleB s ℂ 0 _).symm (scalarOne s _)

def value {A : Cell (SmFT k)} (ε : Aug A) : (mot A).HB s ℂ 0 :=
  pullB s ℂ 0 ((Q k).map ε) (uValue s)

lemma act_value [BettiDescent] [Cell.HBFinite] {s} {A : Cell (SmFT k)}
    (ε : Aug A) (g : Gauge s) : actB g.toBaseGauge (mot A) 0 (value s ε) = value s ε := by
  rw [value, actB_pullB]
  exact congrArg _ (actB_unit _ _)

variable {s}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def omegaClass [Cell.KunB] (p : HP s) (n : ℕ) (pos : 0 < Fintype.card ι)
    {D : Cell (BMat k ι)} (ε : Aug (under D)) : (mot (under D)).HB s ℂ (2*n) :=
  p.operation pos D n (value s ε)

namespace Beacon

variable [BettiDescent]

open PTower

def aug (S : Stair k) (m) : Aug (under (S.L m)) :=
  S.toP m ≫ Cell.singleMap (SmFT.toBase _)

lemma value_toBase (p : HP s) :
    value s (Cell.singleMap (SmFT.pSpace k α).toBase) = cls p α 0 := by
  apply (stripH s α 0).injective
  rw [strip_cls, p.zero]
  change stripSingleB s ℂ 0 (SmFT.pSpace k α) (value s _) = _
  rw [value, stripSingleB_pullB, uValue, LinearEquiv.apply_symm_apply]
  exact pb_scalarOne s _

lemma read_test (p : HP s) (S : Stair k) (m) (i) :
    pullB s ℂ i ((Q k).map (S.toP m)) (cls p _ i) =
      res s i (S.test m) (p.hp _ i) := by
  rw [read_mot]
  change _ = res s i (unsmMap (S.toP m) ≫ (strip _ _).hom) _
  rw [res_comp]
  rfl

lemma read_unit (p : HP s) (S : Stair k) (m) :
    value s (aug S m) = res s 0 (S.test m) (scalarOne s _) := by
  rw [← p.zero, ← read_test, ← value_toBase, value, aug, Functor.map_comp, pullB_comp_apply]
  rfl

variable [Cell.KunB]

lemma beacon (p : HP s) (n : ℕ) (hn : 0 < n) :
    ∃ (L : LineCell k) (l : Aug (under L)) (b : TW k n ⟶ mot (under L))
      (v : (TW k n).HB s ℂ (2*n)), v ≠ 0 ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (pos : 0 < Fintype.card ι)
        (D : Cell (BMat k ι)) (ε : Aug (under D))
        (t : Finset ι) (a : repeatLines L t ⟶ D),
        specializeLine t a ≫ ε = l →
        pullB s ℂ (2*n) (b ≫ (Q k).map (specializeLine t a)) (omegaClass p n pos ε) =
          (t.card.multichoose n : ℂ) • v := by
  obtain ⟨S⟩ := stair_exists k
  obtain ⟨m,f,hf⟩ := target p n hn
  have := S.toP_iso m
  refine ⟨S.L m, aug S m, f ≫ inv ((Q k).map (S.toP m)), _, hf, ?_⟩
  intro ι _ _ pos D ε t a e
  have unit : res s 0 (unsmMap (specializeLine t a)) (value s ε) =
      res s 0 (S.test m) (scalarOne s _) := by
    rw [← read_unit p, ← e, ← read_mot, value, value, ← pullB_comp_apply, ← Functor.map_comp]
  rw [pullB_comp_apply, omegaClass, read_mot,
    p.test_specializeLine pos t n _ a _ (S.formula m (realizes s) p pos t n hn) unit,
    map_smul, ← read_test, ← pullB_comp_apply, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

end Beacon

lemma moment {α : Type} [Fintype α] (c : α → ℕ) (μ : α → ℚ) {n : ℕ} (hn : 0 < n)
    (one : ∑ t, μ t * c t = 1)
    (zero : ∀ l ∈ Finset.Icc 2 n, ∑ t, μ t * (c t : ℚ)^l = 0) :
    ∑ t, μ t * (c t).multichoose n ≠ 0 := by
  have aux (a j : ℕ) (le : a + 1 + j ≤ n) :
      ∑ t, μ t * ((c t : ℚ)^j * (c t).ascFactorial (a+1)) =
        if j = 0 then (a.factorial : ℚ) else 0 := by
    induction a generalizing j with
    | zero =>
      simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, mul_one, add_zero, ← pow_succ]
      split
      · subst j; simpa using one
      · exact zero _ (Finset.mem_Icc.mpr (by omega))
    | succ a ih =>
      trans (∑ t, μ t * ((c t : ℚ)^(j+1) * (c t).ascFactorial (a+1))) +
        ((a:ℚ)+1) * ∑ t, μ t * ((c t : ℚ)^j * (c t).ascFactorial (a+1))
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        rw [Nat.ascFactorial_succ]
        push_cast
        ring
      rw [ih _ (by omega), ih _ (by omega), ite_eq_right (Nat.succ_ne_zero _), zero_add]
      split
      · rw [Nat.factorial_succ]
        push_cast; rfl
      · rw [mul_zero]
  intro eq
  have e := aux (n-1) 0 (by omega)
  rw [Nat.sub_add_cancel hn, ite_eq_left rfl] at e
  apply (Nat.cast_ne_zero (R := ℚ)).mpr (Nat.factorial_ne_zero (n-1))
  rw [← e]
  trans n.factorial * ∑ t, μ t * (c t).multichoose n
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [pow_zero, one_mul, Nat.ascFactorial_eq_factorial_mul_choose',
      Nat.multichoose_eq, Nat.cast_mul]
    ring
  rw [eq, mul_zero]

lemma pull_weighted [BettiDescent] {α : Type} [Fintype α] {M N : DAgm k} (i)
    (f : α → (M ⟶ N)) (μ : α → ℚ) (x : N.HB s ℂ i) :
    pullB s ℂ i (∑ t, μ t • f t) x =
      ∑ t, (μ t : ℂ) • pullB s ℂ i (f t) x := by
  let p : (M ⟶ N) →+ M.HB s ℂ i :=
    { toFun g := pullB s ℂ i g x
      map_zero' := by rw [pullB_zero, LinearMap.zero_apply]
      map_add' _ _ := by rw [pullB_add, LinearMap.add_apply] }
  change p _ = ∑ t, (μ t : ℂ) • p (f t)
  let : Module ℚ (M.HB s ℂ i) := Module.compHom _ (algebraMap ℚ ℂ)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_rat_smul]
  rfl

open scoped Matrix
open KTheory.Stable

abbrev LoopCell (Y : SmFT k) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Cell (SingleObj (GL ι (BMat.Func Y)))

abbrev deploy {Y : SmFT k} (S : LoopCell Y ι) := S.map (BMat.single _ Y)

variable [BettiDescent] [Cell.KunB]

theorem factor_class (sl : DAK.Slant) [CharZero k] (p : HP s)
    (Y : SmFT k) [IsAffine Y.X] (j : ℕ) (hj : 0 < j) (n : ℕ) (hn : 0 < n)
    (ξ : mot ((Cell.single Y).shift j) ⟶ TW k n) :
    ∃ (r : ℕ) (pos : 0 < Fintype.card (Rows r)) (D : Cell (BMat k (Rows r)))
      (ε : Aug (under D)) (S : LoopCell Y (Rows r)) (a : deploy S ⟶ D)
      (y : mot ((Cell.single Y).shift j) ⟶ mot (under (deploy S)))
      (z : TW k n ⟶ mot (under D)),
      (∀ i, 0 ≤ D.deg i) ∧ (∀ i, 0 ≤ S.deg i ∧ S.deg i ≤ j) ∧
      y ≫ (Q k).map (underMap a) = ξ ≫ z ∧
      pullB s ℂ (2*n) z (omegaClass p n pos ε) ≠ 0 := by
  obtain ⟨L,l,b,v,hv,form⟩ := Beacon.beacon p n hn
  obtain ⟨r,μ,D,ε,S,a,t,y,one,zero,lo,range,aug,fac⟩ := (sl Y j hj L l (ξ ≫ b) n).exists
  have pos : 0 < Fintype.card (Rows r) := Fintype.card_pos
  refine ⟨r,pos,D,ε,S,a,y,∑ i, μ i • (b ≫ (Q k).map (specializeLine i (t i))),
    lo,range,fac.trans ?_, ?_⟩
  · rw [Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Linear.comp_smul, Category.assoc]
    rfl
  rw [pull_weighted]
  have eval (i) := form pos D ε i (t i) (aug i)
  simp_rw [eval, ← mul_smul]
  rw [← Finset.sum_smul]
  refine smul_ne_zero ?_ hv
  exact_mod_cast moment Finset.card μ hn one zero

open Pretriangulated

variable [Cell.HBFinite] {g h : Gauge s}

omit [Cell.KunB] in
lemma agree_of_lift {t : Triangle (DAgm k)} (ht : t ∈ distTriang (DAgm k))
    (a : Agree g h t.obj₁.stripped)
    {d : ℤ} {wt : ℕ} (b : BasedB t.obj₂ s d wt)
    (v : t.obj₃.HB s ℂ d) (nv : pullB s ℂ d t.mor₂ v ≠ 0)
    (e : actB g.toBaseGauge _ _ v = actB h.toBaseGauge _ _ v) :
    Agree g h t.obj₃.stripped := by
  intro i x
  change actB g.toBaseGauge _ _ x = actB h.toBaseGauge _ _ x
  obtain ⟨y,hy,ay⟩ : ∃ y, pullB s ℂ i t.mor₂ y = pullB s ℂ i t.mor₂ x ∧
      actB g.toBaseGauge _ _ y = actB h.toBaseGauge _ _ y := by
    by_cases he : i = d
    · subst i
      let σ := (b.gen ℂ).symm
      refine ⟨(σ (pullB s ℂ d t.mor₂ x) / σ (pullB s ℂ d t.mor₂ v)) • v,
        σ.injective ?_, by rw [map_smul, map_smul, e]⟩
      rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀]
      simpa using nv
    exact ⟨0, (b.pure ℂ i he).allEq _ _, by simp⟩
  obtain ⟨z,hz⟩ := (exact_δB_pullB s ℂ ht (sub_add_cancel i 1) (x-y)).mp
    (by rw [map_sub, hy, sub_self])
  rw [show x = _ from (eq_sub_iff_add_eq.mp hz).symm, map_add, map_add,
    ← δB_actB, ← δB_actB, ay, a _ z]

theorem agree_twist (sl : DAK.Slant) [CharZero k] (p : HP s)
    (Y : SmFT k) [IsAffine Y.X]
    (n : ℕ) (j : ℤ) (pos : 0 < j) (hi : j + 1 < 2*n)
    (ξ : mot ((Cell.single Y).shift j) ⟶ TW k n) :
    ∃ (d r : ℕ) (S : LoopCell Y (Rows r)), (∀ i, 0 ≤ S.deg i) ∧
    ((∀ i : ℤ, (∀ l, S.deg l + 1 < i) → Subsingleton (G s (bundle (deploy S)) i)) →
    ∀ (g h : Gauge s), g.chi = 1 → h.chi = 1 → Agree g h (Cell.single Y.toSFT) →
    Detected g h d (Fintype.card (Rows r)) (bundle (deploy S)) →
    ∀ {Z : DAgm k} (f : TW k n ⟶ Z) (b),
    Triangle.mk ξ f b ∈ distTriang (DAgm k) → Agree g h Z.stripped) := by
  obtain ⟨j,rfl⟩ : ∃ j' : ℕ, j = j' := ⟨j.toNat, by omega⟩
  obtain ⟨r,pr,D,ε,S,a,y,z,lo,u,comm,nz⟩ :=
    factor_class sl p Y j (by omega) n (by omega) ξ
  refine ⟨n + (Fintype.card (Rows r) - 1), r, S, fun i => (u i).1, ?_⟩
  intro van g h hg hh curve test Z f b ht
  obtain ⟨w,hw,aw⟩ := p.lift_operation (Beacon.fixLine g hg) (Beacon.fixLine h hh)
    pr n a lo
    (fun i le => van i (fun l => by have := (u l).2; omega))
    test
    ((act_value ε g).trans (act_value ε h).symm)
  obtain ⟨c,hc,_⟩ := complete_distinguished_triangle_morphism _ _ ht
    (triangle_distinguished (underMap a)) y z comm.symm
  refine agree_of_lift ht ?_ (basedBTpow s n) (pullB s ℂ _ c w) ?_ ?_
  · exact Agree.iso (Cell.mapShiftIso _ _ _) (Agree.shift _
      (Agree.iso (Cell.mapSingleIso (SmFT.forget k) Y) curve))
  · rw [← pullB_comp_apply, hc, pullB_comp_apply, triangle_mor₂]
    erw [read_mot, hw]
    exact nz
  · rw [actB_pullB, actB_pullB]
    exact congrArg _ aw

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
