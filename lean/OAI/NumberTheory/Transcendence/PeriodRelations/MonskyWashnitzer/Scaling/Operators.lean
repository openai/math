module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Fibers
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Integrality

/-!
# Additive operators on degree-zero chart rings

Extend from the polynomial level to weak/full completion by a growth
condition, then scalar localization. Sufficient conditions:
* monomial size bound up to additive constant;
* damping at high monomial sizes (allows going from full back to weak).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
namespace Kit

variable (k : Kit)

variable {K : Type} [CommRing K] {F G H : Frame k.O K} {s t u : Face k.ι}

variable (F) in
local instance eAlgebra (s) : Algebra k.O (k.E F s) :=
  ((k.unit F s).comp (k.τ s)).toAlgebra

variable (F) in
local instance wAlgebra (s) : Algebra k.O (F.W (k.τ s)) :=
  ((F.toW (k.τ s)).comp (k.τ s)).toAlgebra

variable (F) in
local instance (s) : IsScalarTower k.O (F.W (k.τ s)) (k.E F s) :=
  IsScalarTower.of_algebraMap_eq' rfl

variable (F) in
def upW (s) : F.W (k.τ s) →ₗ[k.O] k.E F s :=
  (IsScalarTower.toAlgHom k.O _ _).toLinearMap

local instance : IsLocalizedModule F.den (k.upW F s) :=
  isLocalizedModule_iff_isLocalization .. |>.mpr (inferInstanceAs
    (IsLocalization (F.Wden _) _))

abbrev Lin (s t) := k.R s →ₗ[k.O] k.R t

structure Pass (g : k.E F s →+ k.E G t) (f : k.Lin s t) : Prop where
  den : F.den = G.den
  p : F.p = G.p
  smul (r : k.O) (x) : g (r • x) = r • g x
  bridge : ∃ w : F.W (k.τ s) →+ G.W (k.τ t),
    (∀ x, g (F.fromW _ x) = G.fromW _ (w x)) ∧ (∀ a, w (F.toW _ a) = G.toW _ (f a))

variable {k} {g h : k.E F s →+ k.E G t} {f b : k.Lin s t}

namespace Pass

def linear (p : k.Pass g f) : k.E F s →ₗ[k.O] k.E G t :=
  { g with map_smul' := p.smul }

lemma congr (p : k.Pass g f) (q : k.Pass h b)
    (mono : ∀ x, f (k.mono x) = b (k.mono x)) (x) : g x = h x := by
  obtain ⟨w,r,m⟩ := p.bridge
  obtain ⟨z,l,n⟩ := q.bridge
  have : IsHausdorff (powerIdeal F.p (G.W (k.τ t))) (G.W (k.τ t)) := by rw [p.p]; infer_instance
  have eq : w = z := Weak.add_ext (fun a => (m a).trans (Eq.trans
    (congrArg _ (show f a = b a by
      induction a using AddMonoidAlgebra.induction_on with
      | of => exact mono _
      | add _ _ c d => rw [map_add,map_add,c,d]
      | smul _ _ c => rw [map_smul,map_smul,c])) (n a).symm))

  have : IsLocalizedModule F.den (k.upW G t) := by rw [p.den]; infer_instance
  suffices e : p.linear = q.linear from DFunLike.congr_fun e x
  exact IsLocalizedModule.linearMap_ext F.den (k.upW F s) (k.upW G t) (LinearMap.ext fun y =>
    (r y).trans <| eq ▸ (l y).symm)

lemma zero (den : F.den = G.den) (p : F.p = G.p) :
    k.Pass (0 : k.E F s →+ k.E G t) 0 :=
  ⟨den,p,by simp,0,by simp,by simp⟩

lemma comp {a : k.E G t →+ k.E H u} {d : k.Lin t u}
    (p : k.Pass a d) (q : k.Pass g f) :
    k.Pass (a.comp g) (d.comp f) where
  den := q.den.trans p.den
  p := q.p.trans p.p
  smul := by simp [p.smul,q.smul]
  bridge := by
    obtain ⟨w,r,m⟩ := p.bridge; obtain ⟨z,l,n⟩ := q.bridge
    exact ⟨w.comp z,by simp [l,r],by simp [m,n]⟩

lemma add (p : k.Pass g f) (q : k.Pass h b) :
    k.Pass (g + h) (f + b) where
  den := p.den
  p := p.p
  smul := by simp [p.smul,q.smul,smul_add]
  bridge := by
    obtain ⟨w,r,m⟩ := p.bridge; obtain ⟨z,l,n⟩ := q.bridge
    exact ⟨w+z,by simp [l,r],by simp [m,n]⟩

lemma sum {ι : Type} (v : Finset ι) {g : ι → k.E F s →+ k.E F t} {f : ι → k.Lin s t}
    (p : ∀ i, k.Pass (g i) (f i)) :
    k.Pass (∑ i ∈ v, g i) (∑ i ∈ v, f i) := by
  classical
  induction v using Finset.induction_on with
  | empty => simpa using zero (k := k) (s := s) (t := t) (F := F) rfl rfl
  | @insert i _ hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (p i).add ih

end Pass

lemma toW_smul (F : Frame k.O K) (r : k.O) (x : k.R s) :
    F.toW _ (r • x) = r • F.toW (k.τ s) x := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul]; rfl

lemma extend_pass (F G : Frame k.O K) (f : k.Lin s t)
    (den : F.den = G.den) (p : F.p = G.p)
    (ext : ∃ w : F.W (k.τ s) →+ G.W (k.τ t), ∀ a, w (F.toW _ a) = G.toW _ (f a)) :
    ∃ g : k.E F s →+ k.E G t, k.Pass g f := by
  obtain ⟨w,m⟩ := ext
  have : IsHausdorff (powerIdeal F.p (G.W (k.τ t))) (G.W (k.τ t)) := by rw [p]; infer_instance
  have : IsLocalizedModule F.den (k.upW G t) := by rw [den]; infer_instance
  let l : F.W (k.τ s) →ₗ[k.O] G.W (k.τ t) := { w with
    map_smul' := fun r x => by
      suffices e : w.comp (r • AddMonoidHom.id _) = r • w from DFunLike.congr_fun e x
      refine Weak.add_ext fun a => ?_
      change w (r • F.toW _ a) = r • w (F.toW _ a)
      rw [← toW_smul,m,m,map_smul,toW_smul] }
  let g := IsLocalizedModule.map F.den (k.upW F s) (k.upW G t) l
  exact ⟨g.toAddMonoidHom,den,p,map_smul g,w,
    IsLocalizedModule.map_apply F.den (k.upW F s) (k.upW G t) l,m⟩

variable (k)

def ringLin (a : k.R s →+* k.R t) (r : ∀ x, a (k.τ s x) = k.τ t x) : k.Lin s t :=
  ({ a with commutes' := r } : k.R s →ₐ[k.O] k.R t).toLinearMap

lemma pass_map (F : Frame k.O K) (a : k.R s →+* k.R t) (r : ∀ x, a (k.τ s x) = k.τ t x) :
    k.Pass (F.map a (show a.comp _ = _ from RingHom.ext r)).toAddMonoidHom (k.ringLin a r) where
  den := rfl
  p := rfl
  smul x y := by
    change F.map a _ (F.unit _ (k.τ s x) * y) = F.unit _ (k.τ t x) * F.map a _ y
    rw [map_mul,Frame.map_unit,r]
  bridge := ⟨(F.mapW a (RingHom.ext r)).toAddMonoidHom,F.map_fromW _ _,F.mapW_toW _ _⟩

lemma passEC (F : Frame k.O K) (s) :
    k.Pass (k.EC F s).toAddMonoidHom LinearMap.id where
  den := rfl
  p := rfl
  smul x y := by
    change k.EC F s (k.unit F s (k.τ s x) * y) = k.unit F.completed s (k.τ s x) * k.EC F s y
    rw [map_mul,EC_unit]
  bridge := ⟨(F.toCompleted.mapW (τ := k.τ s) (ν := k.τ s) (.id _) rfl).toAddMonoidHom,
    F.toCompleted.map_fromW _ _,F.toCompleted.mapW_toW _ _⟩

lemma pass_mul (F : Frame k.O K) (a : k.R s) :
    k.Pass (.mulLeft (k.unit F s a)) (LinearMap.mulLeft _ a) where
  den := rfl
  p := rfl
  smul _ _ := mul_left_comm ..
  bridge := ⟨.mulLeft (F.toW _ a),fun _ => (map_mul (F.fromW _) ..).symm,
    fun _ => (map_mul (F.toW _) ..).symm⟩

variable {k}

inductive Low (n : ℕ) : k.R s → Prop
  | mono (x : k.M s) (h : k.size x ≤ n) : Low n (k.mono x)
  | smul (r : k.O) {x} : Low n x → Low n (r • x)
  | add {x y} : Low n x → Low n y → Low n (x+y)

namespace Low

variable {n m : ℕ} {x y : k.R s}

lemma le (a : Low n x) (e : n ≤ m) : Low m x := by
  induction a with
  | mono x h => exact .mono x (h.trans e)
  | add => exact .add ‹_› ‹_›
  | smul => exact .smul _ ‹_›

lemma one : Low n (1 : k.R s) :=
  k.mono_zero ▸ mono 0 (k.size_zero ▸ Nat.zero_le _)

lemma const (r : k.O) : Low n (k.τ s r) := by
  simpa only [Algebra.smul_def,mul_one] using (smul (s := s) (n := n) r one)

lemma zero : Low n (0 : k.R s) := (map_zero (k.τ s)) ▸ const 0

lemma mul (a : Low n x) (b : Low m y) : Low (n+m) (x*y) := by
  induction a with
  | add => rw [add_mul]; exact .add ‹_› ‹_›
  | smul => rw [smul_mul_assoc]; exact .smul _ ‹_›
  | mono x h =>
    induction b with
    | add => rw [mul_add]; exact .add ‹_› ‹_›
    | smul => rw [mul_smul_comm]; exact .smul _ ‹_›
    | mono y g => rw [← mono_add]; exact .mono _ ((k.size_add ..).trans (Nat.add_le_add h g))

lemma all (x : k.R s) : ∃ n, Low n x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of x => exact ⟨_,.mono x le_rfl⟩
  | smul _ _ h => exact ⟨_,.smul _ h.choose_spec⟩
  | add _ _ a b =>
    exact ⟨_,.add (a.choose_spec.le (le_max_left ..)) (b.choose_spec.le (le_max_right ..))⟩

lemma of_deg {v : Set (k.R s)} (l : ∀ x ∈ v, Low m x)
    (h : Deg (k.τ s).range v n x) : Low (m*n) x := by
  induction h with
  | const a => obtain ⟨r,rfl⟩ := a; exact const r
  | add => exact .add ‹_› ‹_›
  | @step n x y a _ b => rw [Nat.mul_succ,Nat.add_comm]; exact (l x a).mul b

lemma deg (l : Low n x) :
    Deg (k.τ s).range (k.mono '' {x : k.M s | k.Atom x}) n x := by
  induction l with
  | mono x h => exact (k.mono_deg x).mono h
  | add => exact .add ‹_› ‹_›
  | smul r _ ih => rw [Algebra.smul_def]; exact ih.const_mul ⟨r,rfl⟩

lemma of_growth {x : ℕ → k.R s} (nf : ¬ F.full)
    (g : Growth (F.S (k.τ s)) x) : ∃ m, ∀ i, Low (m*(i+1)) (x i) := by
  rw [Frame.S,ite_eq_right nf] at g
  obtain ⟨v,fin,h⟩ := g
  choose a ha using (all (s := s))
  obtain ⟨m,l⟩ := (fin.image a).exists_le
  exact ⟨m,fun i => of_deg
    (fun x hx => (ha x).le (l _ ⟨x,hx,rfl⟩))
    ((h i).enlarge (by rintro _ ⟨r,_,rfl⟩; exact ⟨_,rfl⟩))⟩

lemma growth {x : ℕ → k.R s} (fin : F.coeff.subtype.Finite)
    (m : ℕ) (h : ∀ i, Low (m*(i+1)) (x i)) :
    Growth (F.S (k.τ s)) x := by
  unfold Frame.S
  split
  · exact .top _
  exact (Growth.of_deg (k.finite_atom.image _) m (fun i => (h i).deg)).of_bounded
    (SBounded.range _ _ fin (fun r => ⟨_,r.prop,rfl⟩))

lemma map (l : Low n x)
    (h : ∀ y, Low (k.size y.val + m) (f (k.mono y))) :
    Low (n+m) (f x) := by
  induction l with
  | mono x a => exact (h x).le (by omega)
  | add => rw [map_add]; exact .add ‹_› ‹_›
  | smul => rw [map_smul]; exact .smul _ ‹_›

lemma sum {ι : Type} {v : Finset ι} {x : ι → k.R s} (h : ∀ i ∈ v, Low n (x i)) :
    Low n (∑ i ∈ v, x i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Low

lemma extend_low (fin : F.coeff.subtype.Finite) (m : ℕ)
    (h : ∀ y, Low (k.size y.val + m) (f (k.mono y))) :
    ∃ g : k.E F s →+ k.E F t, k.Pass g f := by
  refine extend_pass F F f rfl rfl (Weak.exists_mapAdd F.p f.toAddMonoidHom (fun x a => ?_))
  by_cases nf : F.full
  · rw [Frame.S,ite_eq_left nf]; exact .top _
  obtain ⟨n,l⟩ := Low.of_growth nf a
  exact Low.growth fin (n+m) (fun i => ((l i).map h).le (by rw [Nat.add_mul,Nat.mul_succ m]; omega))

def Damp (p m : ℕ) (x : k.R s) : Prop :=
  ∃ y, (∀ i, Low (m*(i+1)) (y i)) ∧ HasDigits p y x

namespace Damp

variable {p m : ℕ} {x y : k.R s}

lemma add : Damp p m x → Damp p m y → Damp p m (x+y) := by
  rintro ⟨_,l,a⟩ ⟨_,r,b⟩
  exact ⟨_,fun i => (l i).add (r i),a.add b⟩

lemma smul (r : k.O) : Damp p m x → Damp p m (r • x) := by
  rintro ⟨_,l,a⟩
  exact ⟨_,fun i => (l i).smul r,a.map (r • AddMonoidHom.id _)⟩

open Digits

lemma zero : Damp p m (0 : k.R s) :=
  ⟨_,fun _ => Low.zero,by intro n; simp [Digits.read,cut]⟩

lemma digit (j : ℕ) (l : Low (m*(j+1)) x) :
    Damp p m ((p:k.R s)^j * x) := by
  let y i := if i = j then x else 0
  refine ⟨y,fun i => ?_,?_⟩
  · by_cases e : i = j
    · subst e; simpa [y] using l
    · simp only [y,e,ite_false]; exact .zero
  have z : cut p y j = 0 :=
    Finset.sum_eq_zero (fun i h => by rw [show y i = 0 from ite_eq_right (Finset.mem_range.mp h).ne,mul_zero])

  have e : (fun i => y (j+i)) = Digits.pure x := by funext; simp [y,Digits.pure]
  simpa only [z,zero_add] using
    HasDigits.of_shift (x := y) (p := p) (a := x) j (by rw [e]; exact HasDigits.pure p x)

lemma map (h : ∀ y, Damp p m (f (k.mono y))) (x) : Damp p m (f x) := by
  induction x using AddMonoidAlgebra.induction_on with
  | of => exact h _
  | add => rw [map_add]; exact add ‹_› ‹_›
  | smul => rw [map_smul]; exact smul _ ‹_›

lemma sum_digits (fin : F.coeff.subtype.Finite) {x : ℕ → k.R s}
    (h : ∀ i, Damp F.p m (x i)) :
    ∃ z, HasDigits F.p (fun i => F.toW (k.τ s) (x i)) z := by
  choose y l r using h
  refine ⟨Weak.series F.p (x := diagonal y) (Low.growth fin m (fun i => ?_)),
    (Weak.hasDigits_iff ..).mpr (fun n => ?_)⟩
  · apply Low.sum; intro ij e
    exact (l _ _).le (Nat.mul_le_mul_left _ (by have := Finset.mem_antidiagonal.mp e; omega))
  rw [Weak.reduce_series, read_diagonal, map_cut]
  apply congrArg (fun g => cut F.p g n)
  funext i
  exact (r i n).symm

end Damp

lemma extend_damp (fin : F.coeff.subtype.Finite) (m : ℕ)
    (h : ∀ y, Damp F.p m (f (k.mono y))) :
    ∃ g : k.E F.completed s →+ k.E F t, k.Pass g f :=
  extend_pass _ _ _ rfl rfl
    (Weak.exists_add_extension (p := F.p) ((F.toW _).toAddMonoidHom.comp f.toAddMonoidHom)
      (fun x _ => Damp.sum_digits fin (fun i => Damp.map h (x i))))

variable (k)

/-! ## Twist operators -/

def byMono (v : k.M s → k.R t) : k.Lin s t :=
  (Finsupp.linearCombination k.O v).comp (AddMonoidAlgebra.coeffLinearEquiv k.O).toLinearMap

lemma byMono_mono (v : k.M s → k.R t) (x) : k.byMono v (k.mono x) = v x :=
  (Finsupp.linearCombination_single k.O 1 x).trans (one_smul _ _)

def along (n : ℕ) (a : s ≤ t) : k.Lin s t :=
  (LinearMap.mulLeft k.O (k.θ a ^ n)).comp (k.ringLin (k.r a) (k.r_base a))

lemma along_mono (n : ℕ) (a : s ≤ t) (x) :
    k.along n a (k.mono x) = k.mono (k.move n a x) := by
  change k.θ a ^ n * k.r a _ = _
  rw [move,mono_add,mono_smul,r_mono]; rfl

lemma move_wt (n : ℕ) (a : s ≤ t) (x) : k.wt (k.move n a x) = k.wt x := by
  rw [move,map_add,map_nsmul,wt_θe,smul_zero,zero_add]; rfl

structure Path (n : ℕ) (o : Option k.ι) (s t : Face k.ι) : Prop where
  finds (x : k.M s) : k.part (k.label n x) = o → ∃ y : k.M t, k.label n y = k.label n x

namespace Path

variable {k} {n : ℕ} {o : Option k.ι} (d : k.Path n o s t)

lemma stay (n : ℕ) (o : Option k.ι) (s : Face k.ι) : k.Path n o s s :=
  ⟨fun x _ => ⟨x,rfl⟩⟩

lemma back (n : ℕ) (i : k.ι) (a : k.Adds i s t) :
    k.Path n (some i) t s :=
  ⟨k.retreat n i a⟩

variable (c : k.O)

def cut : k.Lin s t :=
  k.byMono fun x => if h : k.part (k.label n x) = o then
    c ^ k.wt x • k.mono (d.finds x h).choose else 0

lemma yes {x : k.M s} {y : k.M t} (p : k.part (k.label n x) = o)
    (l : k.label n y = k.label n x) :
    d.cut c (k.mono x) = c ^ k.wt x • k.mono y := by
  rw [cut,byMono_mono,dite_eq_left p,k.label_inj n ((d.finds x p).choose_spec.trans l.symm)]

lemma no {x : k.M s} (p : k.part (k.label n x) ≠ o) :
    d.cut c (k.mono x) = 0 := by rw [cut,byMono_mono,dite_eq_right p]

lemma extend (fin : F.coeff.subtype.Finite) :
    ∃ g : k.E F s →+ k.E F t, k.Pass g (d.cut c) := by
  refine extend_low fin n (fun x => ?_)
  by_cases p : k.part (k.label n x) = o
  · obtain ⟨y,l⟩ := d.finds x p
    rw [d.yes c p l]
    exact .smul _ (.mono _ ((k.size_label n y).2.trans
      (by rw [l]; exact Nat.add_le_add_right (k.size_label n x).1 _)))
  rw [d.no c p]; exact .zero

lemma reverse (n) (s : Face k.ι)
    (fin : F.coeff.subtype.Finite) (rk : RankOne k.O F.p) (small : ¬ IsUnit c) :
    ∃ g : k.E F.completed s →+ k.E F s,
      k.Pass g ((stay n none s).cut c) := by
  obtain ⟨m0,h⟩ := rk.exists_dvd_pow rk.nz small
  let m := m0+1
  refine extend_damp fin (m+n) (fun x => ?_)
  by_cases p : k.part (k.label n x) = none
  · rw [(stay n none s).yes c p rfl]
    let j := k.wt x / m
    have Sm : k.size x ≤ (m+n)*(j+1) :=
      (k.size_none n x p).trans (by
        rw [Nat.add_mul,Nat.mul_succ n]
        exact Nat.add_le_add (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le (by omega))
    have dv : (F.p:k.O)^j ∣ c ^ k.wt x := calc
      _ ∣ (c^m)^j := pow_dvd_pow_of_dvd (h.trans (pow_dvd_pow _ (Nat.le_succ _))) _
      _ ∣ _ := by
        rw [← pow_mul,Nat.mul_comm]
        exact pow_dvd_pow _ (Nat.div_mul_le_self ..)
    obtain ⟨a,e⟩ := dv
    rw [e,mul_smul, Algebra.smul_def,map_pow,map_natCast]
    exact .digit _ (.smul _ (.mono _ Sm))
  rw [(stay n none s).no c p]; exact .zero

variable {v : Face k.ι}

lemma square (e : k.Path n o u v) (a : s ≤ u) (b : t ≤ v) (x) :
    k.along n b (d.cut c (k.mono x)) =
      e.cut c (k.along n a (k.mono x)) := by
  rw [along_mono]
  by_cases p : k.part (k.label n x) = o
  · obtain ⟨y,l⟩ := d.finds x p
    rw [d.yes c p l,map_smul,along_mono]
    rw [e.yes (y := k.move n b y),move_wt]
    · rwa [move_label]
    · rwa [move_label,move_label]
  rw [d.no c p,map_zero,e.no]
  rwa [move_label]

lemma after (a : t ≤ s) (x) :
    d.cut c (k.along n a (k.mono x)) =
      (stay n o t).cut c (k.mono x) := by
  rw [along_mono]
  by_cases p : k.part (k.label n x) = o
  · rw [(stay n o t).yes c p rfl,d.yes (y := x),move_wt]
    · rwa [move_label]
    · rw [move_label]
  rw [(stay n o t).no c p,d.no]
  rwa [move_label]

lemma sum (n) (x : k.M s) :
    ∑ o : Option k.ι, (stay n o s).cut c (k.mono x) =
    k.scale c s (k.mono x) := by
  rw [Fintype.sum_eq_single (k.part (k.label n x))]
  · rw [(stay ..).yes c rfl rfl,scale_mono]; exact Algebra.smul_def ..
  intro o ne; exact (stay ..).no c (Ne.symm ne)

end Path

namespace Twist

open Kit.Mod

variable {k} (F : Frame k.O K) (d : ℤ) (n : ℕ) (c : k.O)

abbrev row := (twistPair F n).box d

abbrev res (a : s ≤ t) : k.E F s →+ k.E F t :=
  ((twistModel F n).res a).toAddMonoidHom

abbrev vert (s) : k.E F s →+ k.E F.completed s :=
  (twistPair F n).compare s

abbrev shrink (s) : k.E F s →+ k.E F s :=
  ((twistModel F n).map (twistModel F n) (twistHom n (some c)) s).toAddMonoidHom

lemma res_pass (a : s ≤ t) : k.Pass (res F n a) (k.along n a) := by
  have eq : res F n a =
      (AddMonoidHom.mulLeft (k.unit F t (k.θ a ^ n))).comp (k.ER F a).toAddMonoidHom :=
    DFunLike.ext _ _ (fun x => Model.twist_res a x)
  rw [eq]
  exact (k.pass_mul F _).comp (k.pass_map F _ (k.r_base a))

lemma vert_pass (s) : k.Pass (vert F n s) LinearMap.id := by
  have eq : vert F n s = (k.EC F s).toAddMonoidHom :=
    DFunLike.ext _ _ (fun x => Model.twist_compare x)
  rw [eq]; exact k.passEC F s

lemma shrink_pass (s) : k.Pass (shrink F n c s) (k.ringLin (k.scale c s) (k.scale_base c s)) := by
  have eq : shrink F n c s = (k.ES F (some c) s).toAddMonoidHom :=
    DFunLike.ext _ _ (fun x => Model.twist_map _ x)
  rw [eq]
  exact k.pass_map F _ _

variable {n} (fin : F.coeff.subtype.Finite)
  {o : Option k.ι} (h : k.Path n o s t)
  {v : Face k.ι}

def cut := (h.extend c fin).choose

lemma cut_pass : k.Pass (cut F c fin h) (h.cut c) :=
  (h.extend c fin).choose_spec

lemma cut_vert (x) :
    cut F.completed c fin h (vert F n s x) =
      vert F n t (cut F c fin h x) :=
  ((cut_pass F.completed c fin h).comp (vert_pass F n s)).congr
    ((vert_pass F n t).comp (cut_pass F c fin h)) (fun _ => rfl) x

lemma cut_res (e : k.Path n o u v) (a : s ≤ u) (b : t ≤ v) (x) :
    res F n b (cut F c fin h x) = cut F c fin e (res F n a x) :=
  ((res_pass F n b).comp (cut_pass F c fin h)).congr
    ((cut_pass F c fin e).comp (res_pass F n a)) (h.square c e a b) x

lemma cut_sum (n) (x : k.E F s) :
    ∑ o : Option k.ι, cut F c fin (Path.stay n o s) x =
      shrink F n c s x := by
  rw [← AddMonoidHom.finsetSum_apply]
  exact (Pass.sum _ (fun o => cut_pass F c fin (Path.stay n o s))).congr
    (shrink_pass F n c s)
    (fun y => by rw [LinearMap.sum_apply]; exact Path.sum c n y) x

def chunk : (row F d n).obj s ⟶ₖ (row F d n).obj t :=
  Band.map d _ _ (cut_vert F c fin h)

lemma square (e : k.Path n o u v) (a : s ≤ u) (b : t ≤ v) :
    ((row F d n).map b).comp (chunk F d c fin h) =
    (chunk F d c fin e).comp ((row F d n).map a) :=
  Cx.Hom.ext (fun _ x => Band.ext
    (cut_res F c fin h e a b (Band.left x))
    (cut_res F.completed c fin h e a b (Band.right x)))

def piece (n) (o : Option k.ι) : (row F d n).Hom (row F d n) where
  app s := chunk F d c fin (Path.stay n o s)
  nat _ := square ..

lemma cut_after (a : t ≤ s) (x) :
    cut F c fin h (res F n a x) =
      cut F c fin (Path.stay n o t) x :=
  ((cut_pass F c fin h).comp (res_pass F n a)).congr
    (cut_pass F c fin _) (h.after c a) x

open Box

lemma cut_kill (i : k.ι) (n0 : 0 < n) (h : k.Path n (some i) s t)
    (a : grow i ∅ ≤ s) (x) :
    cut F c fin h (res F n a x) = 0 :=
  ((cut_pass F c fin h).comp (res_pass F n a)).congr (Pass.zero rfl rfl)
    (fun y => by
      change h.cut c (k.along n a (k.mono y)) = 0
      rw [along_mono,h.no]
      rw [move_label]
      exact k.not_singleton n n0 i (by simp [grow]) y) x

lemma some_zero (i : k.ι) (n0 : 0 < n) (m : ℤ) :
    (piece F d c fin n (some i)).ce.H m = 0 := by
  have p (s : Face k.ι) : k.Path n (some i) (grow i s.val) s :=
    Path.back n i ⟨le_grow i s, Finset.mem_insert_self .., fun _ h =>
      (Finset.mem_insert.mp h).elim (Or.inr <| Eq.symm ·) Or.inl⟩
  refine hinge i _ (fun s => chunk F d c fin (p s)) (fun _ => square ..) ?_ ?_ m
  · intro s
    have a := grow_mono i (Finset.empty_subset s.val)
    exact Cx.Hom.ext (fun _ x => Band.ext
      (cut_kill F c fin i n0 (p s) a (Band.left x))
      (cut_kill F.completed c fin i n0 (p s) a (Band.right x)))
  · intro s
    exact Cx.Hom.ext (fun _ x => Band.ext
      (cut_after F c fin (p s) (le_grow i s) (Band.left x))
      (cut_after F.completed c fin (p s) (le_grow i s) (Band.right x)))

def mid (n : ℕ) : Box k.ι where
  obj s := Band d (.id (k.E F.completed s))
  map a := Band.map d (res F.completed n a) (res F.completed n a) (fun _ => rfl)
  id s := Cx.Hom.ext (fun _ x => Band.ext
    ((twistModel F.completed n).res_id s (Band.left x))
    ((twistModel F.completed n).res_id s (Band.right x)))
  comp a b := Cx.Hom.ext (fun _ x => Band.ext
    ((twistModel F.completed n).res_comp a b (Band.left x))
    ((twistModel F.completed n).res_comp a b (Band.right x)))

lemma none_zero (n) (rk : RankOne k.O F.p) (small : ¬ IsUnit c) (m : ℤ) :
    (piece F d c fin n none).ce.H m = 0 := by
  let p (s : Face k.ι) := Path.stay n none s
  choose g pass using (fun s => Path.reverse c n s fin rk small)
  have left (s x) : g s (vert F n s x) = cut F c fin (p s) x :=
    ((pass s).comp (vert_pass F n s)).congr (cut_pass F c fin (p s)) (fun _ => rfl) x
  have right (s x) : cut F.completed c fin (p s) x = vert F n s (g s x) :=
    (cut_pass F.completed c fin (p s)).congr ((vert_pass F n s).comp (pass s))
      (fun _ => rfl) x
  have nat {s t} (a : s ≤ t) (x) : res F n a (g s x) = g t (res F.completed n a x) :=
    ((res_pass F n a).comp (pass s)).congr ((pass t).comp (res_pass F.completed n a))
      ((p s).square c (p t) a a) x
  let l : (row F d n).Hom (mid F d n) :=
    { app := fun s => Band.map d (vert F n s) (.id _) (fun _ => rfl)
      nat := fun a => Cx.Hom.ext (fun _ x => Band.ext
        ((twistModel F n).compare_res (twistModel F.completed n) a (Band.left x)).symm rfl) }
  let r : (mid F d n).Hom (row F d n) :=
    { app := fun s => Band.map d (g s) (cut F.completed c fin (p s)) (right s)
      nat := fun a => Cx.Hom.ext (fun _ x => Band.ext (nat a (Band.left x))
        (cut_res F.completed c fin (p _) (p _) a a (Band.right x))) }
  have eq : r.ce.comp l.ce = (piece F d c fin n none).ce :=
    ce_comp (fun s => Cx.Hom.ext (fun _ x => Band.ext (left s (Band.left x)) rfl))
  have : Subsingleton ((mid F d n).ce.H m) :=
    acyclic_ce _ (fun _ => Cx.fiber.acyclic_iff.mpr (Band.qiso_single Function.bijective_id)) m
  rw [← eq,Cx.Hom.comp_H, show l.ce.H m = 0 from DFunLike.ext _ _ (fun _ => Subsingleton.elim ..)]
  simp

include fin in
theorem dies (rk : RankOne k.O F.p) (small : ¬ IsUnit c) :
    TwistDies F d c := by
  intro n pos m
  refine ce_sum_zero _ (piece F d c fin n) (fun s q x => Band.ext ?_ ?_) ?_
  · erw [map_sum]
    exact cut_sum F c fin n (Band.left x)
  · erw [map_sum]
    exact cut_sum F.completed c fin n (Band.right x)
  rintro (_ | i)
  · exact none_zero F d c fin n rk small m
  · exact some_zero F d c fin i pos m

end Twist

end Kit
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
