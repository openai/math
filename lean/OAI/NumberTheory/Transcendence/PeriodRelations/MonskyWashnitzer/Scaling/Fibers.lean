module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Resolution
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ValuationFrame
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Change-of-enhancement fibers of modules

Modeling each enhancement by any scalar extension as convenient.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
namespace Kit

variable (k : Kit)

variable {K : Type} [CommRing K] (F : Frame k.O K)

abbrev E (s) := F.enhance (k.τ s)
abbrev unit (s) := F.unit (k.τ s)

variable {s t p : Face k.ι}

def ER (h : s ≤ t) : k.E F s →+* k.E F t :=
  F.map (k.r h) (RingHom.ext (k.r_base h))

def ES : (c : Option k.O) → (s : Face k.ι) → k.E F s →+* k.E F s
  | none, _ => .id _
  | some c, s => F.map (k.scale c s) (RingHom.ext (k.scale_base c s))

lemma ER_unit (h : s ≤ t) (x) : k.ER F h (k.unit F s x) = k.unit F t (k.r h x) :=
  F.map_unit ..

lemma ES_unit (c) (s) (x) : k.ES F c s (k.unit F s x) = k.unit F s (k.act c s x) := by
  cases c
  · rfl
  · exact F.map_unit ..

def EC (s) : k.E F s →+* k.E F.completed s :=
  F.toCompleted.map (.id _) rfl

lemma EC_unit (s) (x) : k.EC F s (k.unit F s x) = k.unit F.completed s x :=
  F.toCompleted.map_unit ..

lemma map_congr {a b : k.R s →+* k.R t}
    {ha : a.comp (k.τ s) = k.τ t} {hb : b.comp (k.τ s) = k.τ t}
    (e : a = b) : F.map a ha = F.map b hb := by subst e; rfl

lemma ER_id (s) : k.ER F (le_refl s) = .id _ :=
  (k.map_congr F (k.r_id s)).trans (F.map_id _)

lemma ER_comp (h : s ≤ t) (g : t ≤ p) (x) :
    k.ER F g (k.ER F h x) = k.ER F (h.trans g) x :=
  RingHom.congr_fun
    (show (k.ER F g).comp (k.ER F h) = k.ER F (h.trans g)
     from (F.map_comp ..).symm.trans (k.map_congr F (k.r_comp h g))) _

lemma ES_ER (c) (h : s ≤ t) (x) :
    k.ES F c t (k.ER F h x) = k.ER F h (k.ES F c s x) := by
  cases c with
  | none => rfl
  | some c =>
    rw [← RingHom.comp_apply, ← RingHom.comp_apply (k.ER F h)]
    simp only [ES,ER,← F.map_comp]
    exact RingHom.congr_fun (k.map_congr F (RingHom.ext (k.scale_r c h))) _

lemma EC_map (f : k.R s →+* k.R t) (h : f.comp (k.τ s) = k.τ t) (x) :
    k.EC F t (F.map f h x) = F.completed.map f h (k.EC F s x) :=
  RingHom.congr_fun
    (((Frame.Compatible.id F).map_comp F.toCompleted f (.id _) h rfl h).symm.trans
      (F.toCompleted.map_comp (Frame.Compatible.id _) (.id _) f rfl h h)) _

lemma EC_ER (h : s ≤ t) (x) : k.EC F t (k.ER F h x) =
    k.ER F.completed h (k.EC F s x) :=
  k.EC_map ..

lemma EC_ES (c) (s) (x) : k.EC F s (k.ES F c s x) =
    k.ES F.completed c s (k.EC F s x) := by
  cases c
  · rfl
  · exact k.EC_map ..

namespace Mod

variable {k} (X : k.Mod)

structure Model (X : k.Mod) where
  M (s : Face k.ι) : Type
  [add (s : _) : AddCommGroup (M s)]
  [module_ (s : _) : Module (k.E F s) (M s)]
  mkMap (s : _) : X.M s → M s
  bc (s : _) : IsBC (k.unit F s) (mkMap s)

attribute [instance] Model.add Model.module_

open scoped TensorProduct in
def std : X.Model F where
  M s := letI := (k.unit F s).toAlgebra; (k.E F s) ⊗[k.R s] X.M s
  mkMap s x := letI := (k.unit F s).toAlgebra; 1 ⊗ₜ x
  bc s := letI := (k.unit F s).toAlgebra; IsBC.tensor ..

def twistModel (n : ℕ) : (k.twist n).Model F where
  M := k.E F
  mkMap s := k.unit F s
  bc _ := IsBC.ringHom _

namespace Model

variable {F X} {G : Frame k.O K} {Y : k.Mod}
  (M : Model F X) (N : Model G Y)

def lift {a : k.R s →+* k.R t} (b : k.E F s →+* k.E G t)
    (e : ∀ x, b (k.unit F s x) = k.unit G t (a x))
    (f : X.M s →ₛₗ[a] Y.M t) : M.M s →ₛₗ[b] N.M t :=
  (M.bc s).liftₛₗ b
    { toFun := fun x => N.mkMap t (f x)
      map_add' := by intros; rw [map_add, (N.bc t).map_add]
      map_smul' := by
        intros
        rw [LinearMap.map_smulₛₗ,(N.bc t).map_smul, RingHom.comp_apply,e] }

lemma lift_mk {a : k.R s →+* k.R t} (b : k.E F s →+* k.E G t)
    (e : ∀ x, b (k.unit F s x) = k.unit G t (a x))
    (f : X.M s →ₛₗ[a] Y.M t) (x) :
    M.lift N b e f (M.mkMap s x) = N.mkMap t (f x) :=
  (M.bc s).liftₛₗ_apply ..

def res (h : s ≤ t) :=
  M.lift M _ (k.ER_unit F h) (X.res h)

def map {c} (N : Model F Y) (f : X.Hom Y c) (s) :=
  M.lift N _ (k.ES_unit F c s) (f.map s)

def compare (N : Model F.completed X) (s) :=
  M.lift N (a := .id _) _ (k.EC_unit F s) LinearMap.id

lemma res_mk (h : s ≤ t) (x) :
    M.res h (M.mkMap s x) = M.mkMap t (X.res h x) :=
  M.lift_mk ..

lemma map_mk {c} (N : Model F Y) (f : X.Hom Y c) (s x) :
    M.map N f s (M.mkMap s x) = N.mkMap s (f.map s x) :=
  M.lift_mk ..

lemma compare_mk (N : Model F.completed X) (s x) :
    M.compare N s (M.mkMap s x) = N.mkMap s x :=
  M.lift_mk ..

lemma res_id (s x) : M.res (le_refl s) x = x := by
  induction x using (M.bc s).induction with
  | add _ _ a b => rw [map_add,a,b]
  | smul =>
    rw [LinearMap.map_smulₛₗ,res_mk,X.id]
    next r x => rw [RingHom.congr_fun (k.ER_id F s) r]; rfl

lemma res_comp (h : s ≤ t) (g : t ≤ p) (x) :
    M.res g (M.res h x) = M.res (h.trans g) x := by
  induction x using (M.bc s).induction with
  | add _ _ a b => simp only [map_add,a,b]
  | smul => simp only [LinearMap.map_smulₛₗ,res_mk,ER_comp,X.comp]

lemma map_nat (N : Model F Y) {c} (f : X.Hom Y c) (h : s ≤ t) (x) :
    N.res h (M.map N f s x) = M.map N f t (M.res h x) := by
  induction x using (M.bc s).induction with
  | add _ _ a b => simp only [map_add,a,b]
  | smul => simp only [LinearMap.map_smulₛₗ,res_mk,map_mk,ES_ER,f.nat]

lemma compare_res (N : Model F.completed X) (h : s ≤ t) (x) :
    M.compare N t (M.res h x) = N.res h (M.compare N s x) := by
  induction x using (M.bc s).induction with
  | add _ _ a b => simp only [map_add,a,b]
  | smul => simp only [LinearMap.map_smulₛₗ,res_mk,compare_mk,EC_ER]

lemma compare_map (N : Model F Y) (P : Model F.completed X) (Q : Model F.completed Y)
    {c} (f : X.Hom Y c) (s x) :
    N.compare Q s (M.map N f s x) = P.map Q f s (M.compare P s x) := by
  induction x using (M.bc s).induction with
  | add _ _ a b => simp only [map_add,a,b]
  | smul => simp only [LinearMap.map_smulₛₗ,map_mk,compare_mk,EC_ES]

variable {Y Z W : k.Mod}

lemma switch
    (N : Model F Y) (P : Model F Z) (Q : Model F W)
    {c} (f : X.Hom Y none) (g : Y.Hom W c) (a : X.Hom Z c) (b : Z.Hom W none)
    {s} (e : ∀ x, g.map s (f.map s x) = b.map s (a.map s x)) (x) :
    N.map Q g s (M.map N f s x) = P.map Q b s (M.map P a s x) := by
  induction x using (M.bc s).induction with
  | add _ _ r t => simp only [map_add,r,t]
  | smul =>
    simp only [LinearMap.map_smulₛₗ,map_mk,e]
    rfl

open Filter

lemma sum_late {ι : Type} {Y : ι → k.Mod} (N : ∀ i, Model F (Y i))
    (p : ∀ i, X.Hom (Y i) none) (j : ∀ i, (Y i).Hom X none)
    {s} (e : ∀ x, ∀ᶠ u : Finset ι in atTop, ∑ i ∈ u, (j i).map s ((p i).map s x) = x)
    (x) :
    ∀ᶠ u : Finset ι in atTop, ∑ i ∈ u, (N i).map M (j i) s (M.map (N i) (p i) s x) = x := by
  induction x using (M.bc s).induction with
  | add _ _ a b =>
    filter_upwards [a,b] with u r t
    simp only [map_add,Finset.sum_add_distrib,r,t]

  | smul r x =>
    filter_upwards [e x] with u h
    simp only [LinearMap.map_smulₛₗ,map_mk,← Finset.smul_sum]
    rw [show ∑ i ∈ u, M.mkMap s ((j i).map s ((p i).map s x)) = M.mkMap s x from
      (map_sum (M.bc s).linearMap _ _).symm.trans (congrArg (M.mkMap s) h)]
    rfl

variable {n : ℕ}

lemma twist_res (h : s ≤ t) (x : k.E F s) :
    (twistModel F n).res h x = k.unit F t (k.θ h ^ n) * k.ER F h x := by
  have e : x = x • (twistModel F n).mkMap s (1:k.R s) := by
    change _ = x * k.unit F s 1
    rw [map_one,mul_one]
  erw [e,LinearMap.map_smulₛₗ,res_mk]
  change k.ER F h x * k.unit F t (k.θ h ^ n * k.r h 1) = k.unit F t (k.θ h ^ n) * k.ER F h (x * k.unit F s 1)
  rw [map_one,map_one,mul_one,mul_one,mul_comm]

lemma twist_map (c) (x : k.E F s) :
    (twistModel F n).map (twistModel F n) (twistHom n c) s x = k.ES F c s x := by
  have e : x = x • (twistModel F n).mkMap s (1:k.R s) := by
    change _ = x * k.unit F s 1
    rw [map_one,mul_one]
  erw [e,LinearMap.map_smulₛₗ,map_mk]
  change k.ES F c s x * k.unit F s (k.act c s 1) = k.ES F c s (x * k.unit F s 1)
  rw [map_one,map_one,mul_one,mul_one]

lemma twist_compare (x : k.E F s) :
    (twistModel F n).compare (twistModel F.completed n) s x = k.EC F s x := by
  have e : x = x • (twistModel F n).mkMap s (1:k.R s) := by
    change _ = x * k.unit F s 1
    rw [map_one,mul_one]
  erw [e,LinearMap.map_smulₛₗ,compare_mk]
  change k.EC F s x * k.unit F.completed s 1 = k.EC F s (x * k.unit F s 1)
  rw [map_one,map_one,mul_one,mul_one]

open Function

lemma ses (N : Model F Y) (P : Model F Z) (f : X.Hom Y none) (g : Y.Hom Z none)
    (h : Injective (f.map s) ∧ Exact (f.map s) (g.map s) ∧ Surjective (g.map s))
    (flat : (k.unit F s).Flat) :
    Injective (M.map N f s) ∧ Exact (M.map N f s) (N.map P g s) ∧ Surjective (N.map P g s) :=
  ⟨IsBC.map_injective (f.map s) (M.map N f s) (M.bc s) (N.bc s) (M.map_mk N f s) h.1 flat,
    IsBC.map_exact_or (f.map s) (g.map s) (M.map N f s) (N.map P g s)
      (M.bc s) (N.bc s) (P.bc s) (M.map_mk N f s) (N.map_mk P g s) h.2.1 (.inr flat),
    IsBC.map_surjective (g.map s) (N.map P g s) (P.bc s)
      (i₁ := N.mkMap s) (N.map_mk P g s) h.2.2⟩

end Model

structure Pair (X : k.Mod) where
  fg : X.Model F
  gp : X.Model F.completed

def standard : X.Pair F := ⟨X.std _,X.std _⟩

def twistPair (n : ℕ) : (k.twist n).Pair F := ⟨twistModel ..,twistModel ..⟩

namespace Pair

open Cx

variable {F X} {Y Z W : k.Mod}
  (M : Pair F X) (N : Pair F Y) (P : Pair F Z) (Q : Pair F W) (d : ℤ)

abbrev compare (s) := (M.fg.compare M.gp s).toAddMonoidHom

def box : Box k.ι where
  obj s := Band d (M.compare s)
  map h := Band.map d (M.fg.res h).toAddMonoidHom (M.gp.res h).toAddMonoidHom
    (fun x => (M.fg.compare_res M.gp h x).symm)
  id s := Cx.Hom.ext (fun _ x => Band.ext (M.fg.res_id s (Band.left x)) (M.gp.res_id s (Band.right x)))
  comp h g := Cx.Hom.ext (fun _ x => Band.ext
    (M.fg.res_comp h g (Band.left x)) (M.gp.res_comp h g (Band.right x)))

variable {c : Option k.O}

def hom (f : X.Hom Y c) : (M.box d).Hom (N.box d) where
  app s := Band.map d (M.fg.map N.fg f s).toAddMonoidHom (M.gp.map N.gp f s).toAddMonoidHom
    (fun x => (M.fg.compare_map N.fg M.gp N.gp f s x).symm)
  nat h := Cx.Hom.ext (fun _ x => Band.ext
    (M.fg.map_nat N.fg f h (Band.left x)) (M.gp.map_nat N.gp f h (Band.right x)))

lemma square {f : X.Hom Y none} {g : Y.Hom W c} {a : X.Hom Z c} {b : Z.Hom W none}
    (e : ∀ s x, g.map s (f.map s x) = b.map s (a.map s x)) :
    (N.hom Q d g).ce.comp (M.hom N d f).ce =
      (P.hom Q d b).ce.comp (M.hom P d a).ce :=
  Box.ce_square (fun s => Cx.Hom.ext (fun _ x => Band.ext
    (M.fg.switch N.fg P.fg Q.fg f g a b (e s) (Band.left x))
    (M.gp.switch N.gp P.gp Q.gp f g a b (e s) (Band.right x))))

lemma short (ex : Exactness) (ben : F.Benign) (f : X.Hom Y none) (g : Y.Hom Z none)
    (h : ∀ s, Function.Injective (f.map s) ∧ Function.Exact (f.map s) (g.map s) ∧
      Function.Surjective (g.map s)) :
    ShortExact (M.hom N d f).ce (N.hom P d g).ce := by
  refine Box.ce_short (fun s => ?_)
  apply ShortExact.fiber_maps
  · symm; apply single.desc_ext; intro x; apply single.ext; exact M.fg.compare_map N.fg M.gp N.gp f s x
  · symm; apply single.desc_ext; intro x; apply single.ext; exact N.fg.compare_map P.fg N.gp P.gp g s x
  · apply Band.short_single; exact M.fg.ses N.fg P.fg f g (h s) (ex ben (k.finiteType s)).flat
  · apply Band.short_single; exact M.gp.ses N.gp P.gp f g (h s) (ex ben.completed (k.finiteType s)).flat

lemma high (n : ℤ) (h : d + Fintype.card k.ι < n) : Subsingleton ((M.box d).ce.H n) :=
  Box.vanish n (fun _ _ _ _ => Band.subsingleton (by omega) (by omega))

open Filter

lemma detect {ι : Type} {Z : ι → k.Mod} (T : ∀ i, Pair F (Z i))
    (p : ∀ i, X.Hom (Z i) none) (j : ∀ i, (Z i).Hom X none)
    (e : ∀ s x, ∀ᶠ u : Finset ι in atTop, ∑ i ∈ u, (j i).map s ((p i).map s x) = x)
    (g : (M.box d).Hom (N.box d)) {n : ℤ}
    (h : ∀ i, (g.ce.comp ((T i).hom M d (j i)).ce).H n = 0) :
    g.ce.H n = 0 := by
  let r i := M.hom (T i) d (p i)
  let l i := (T i).hom M d (j i)
  refine Box.finite_support g (fun i => g.comp ((l i).comp (r i))) ?_ ?_
  · intro s q x
    filter_upwards [M.fg.sum_late (fun i => (T i).fg) p j (e s) (Band.left x),
      M.gp.sum_late (fun i => (T i).gp) p j (e s) (Band.right x)] with u a b
    suffices eq : ∑ i ∈ u, ((l i).app s).f q (((r i).app s).f q x) = x from
      (map_sum ((g.app s).f q) _ _).symm.trans (congrArg _ eq)
    apply Band.ext
    · erw [map_sum]; exact a
    · erw [map_sum]; exact b
  intro i
  rw [← Box.ce_comp (f := r i) (g := g.comp (l i)) (fun _ => rfl)]

  rw [← Box.ce_comp (f := l i) (g := g) (fun _ => rfl), Cx.Hom.comp_H,
    show (g.ce.comp (l i).ce).H n = 0 from h i]; rfl

end Pair

/-- Remaining input for prozero. A single transition on a negative twist. -/
def TwistDies (d : ℤ) (c : k.O) : Prop :=
  ∀ n, 0 < n → ∀ m : ℤ,
    ((twistPair F n).hom (twistPair F n) d (twistHom n (some c))).ce.H m = 0

variable {X F} {Y : k.Mod} {d : ℤ}

lemma cover_dies {c} (small : TwistDies F d c)
    (M : Pair F X.cover) (N : Pair F Y.cover)
    (f : X.Hom Y (some c)) (m : ℤ) :
    (M.hom N d f.cover).ce.H m = 0 := by
  refine M.detect N d (Z := fun g : X.Gen => k.twist g.n) (fun g => twistPair F g.n) X.pr X.inj
    (fun s x => X.split x) _ ?_
  intro g
  rw [(twistPair F g.n).square M (twistPair F g.n) N d
    (f := X.inj g) (g := f.cover) (a := twistHom g.n (some c)) (b := Y.inj (g.map f))
    (fun s => f.cover_inj s g), Cx.Hom.comp_H, small _ g.pos]
  simp

section

variable {c : ℕ → k.O}
  {Z : ℕ → k.Mod} (M : ∀ i, Pair F (Z i))
  (f : ∀ i, (Z i).Hom (Z (i+1)) (some (c i)))

def sequence (d : ℤ) : Ladder :=
  boxes (fun i => (M i).box d) (fun i => (M i).hom (M _) d (f i))

def level {Y : ℕ → k.Mod} (N : ∀ i, Pair F (Y i))
    (g : ∀ i, (Y i).Hom (Y (i+1)) (some (c i)))
    (a : ∀ i, (Z i).Hom (Y i) none)
    (e : ∀ i s x, (g i).map s ((a i).map s x) = (a (i+1)).map s ((f i).map s x)) :
    Ladder.Hom (sequence M f d) (sequence N g d) :=
  ⟨fun i => ((M i).hom (N i) d (a i)).ce, fun i =>
    (M i).square (N i) (M (i+1)) (N (i+1)) d
      (f := a i) (g := g i) (a := f i) (b := a (i+1)) (e i)⟩

lemma pass (ex : Exactness) (ben : F.Benign) {D m l}
    {V W : ℕ → k.Mod} (L : ∀ i, Pair F (V i)) (N : ∀ i, Pair F (W i))
    (u : ∀ i, (V i).Hom (V (i+1)) (some (c i)))
    (v : ∀ i, (W i).Hom (W (i+1)) (some (c i)))
    (a : ∀ i, (V i).Hom (W i) none)
    (b : ∀ i, (W i).Hom (Z i) none)
    (ae : ∀ i s x, (v i).map s ((a i).map s x) = (a (i+1)).map s ((u i).map s x))
    (be : ∀ i s x, (f i).map s ((b i).map s x) = (b (i+1)).map s ((v i).map s x))
    (ses : ∀ i s, Function.Injective ((a i).map s) ∧ Function.Exact ((a i).map s) ((b i).map s) ∧
      Function.Surjective ((b i).map s))
    (hu : (sequence L u d).Dies (m+1) D l)
    (hv : ∀ i < D, (((N i).hom (N _) d (v i)).ce.H m) = 0) :
    (sequence M f d).Dies m D (l+1) :=
  Ladder.right (level L u N v a ae) (level N v M f b be)
    (fun i => (L i).short (N i) (M i) d ex ben (a i) (b i) (ses i))
    hu (Ladder.dies_one hv)

lemma dies (ex : Exactness) (ben : F.Benign) {D : ℕ}
    (small : ∀ i < D, TwistDies F d (c i)) (q : ∀ i, (Z i).QC)
    (l : ℕ) (m : ℤ) (high : d + Fintype.card k.ι < m+l) :
    (sequence M f d).Dies m D l := by
  induction l generalizing Z m with
  | zero =>
    exact fun {i j} _ _ _ _ => ((M j).high d m (by omega)).elim ..
  | succ l ih =>
    let A i := standard F (Z i).rel
    let B i := standard F (Z i).cover

    intro x y
    exact pass M f ex ben A B (fun i => (f i).rel) (fun i => (f i).cover)
      (fun i => (Z i).inc) (fun i => (Z i).aug)
      (fun i s x => ((f i).cover_inc s x).symm)
      (fun i s x => ((f i).cover_aug s x).symm)
      (fun i => (q i).ses)
      (ih A (fun i => (f i).rel) (fun i => (q i).rel) (m+1) (by omega))
      (fun i h => cover_dies (small i h) (B i) (B (i+1)) (f i) m)

end
end Mod
end Kit
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
