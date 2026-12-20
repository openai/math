module
public import OAI.NumberTheory.RankCircuits.Crystal.Crease
public import OAI.NumberTheory.RankCircuits.Crystal.Recess

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Brew
variable {E : Env} {J : Job E} {q : Nat.Primes}
open Stave Real Divisor

local notation "G" => Grid J.d

open Recess
def Steady {X : Type*} (f : FinEmb J.K q → X) :=
  ∀ v w, (∀ a, ‖v a‖ = ‖w a‖) → f v = f w


variable (J q) in
def labor (N n : ℕ) := fee J.K q N n + 20 * log J.d

variable (J q) in
def pallet (N n k : ℕ) := arch (labor J q N n) + twine J k • J.reserve

variable {d e j k N n : ℕ}

def Paged (q : Nat.Primes) (N n k : ℕ) (x : J.K) :=
  (pallet J q N n k).Cost x ∧ (∀ v : FinEmb J.K q, ‖v x‖ = 1) ∧
  (∀ p : Nat.Primes, J.Test p → p.val ≤ N → ∀ v : FinEmb J.K p, ‖v x‖ = 1)

lemma Paged.inc {k' : ℕ} {x : J.K} (h : Paged q N n k x) (hk : k ≤ k') :
    Paged q N n k' x :=
  ⟨h.1.mono (add_le_add le_rfl (nsmul_le_nsmul_left J.reserve_nonneg (by unfold twine; gcongr))),h.2⟩

open Classical in
def blank (J : Job E) (i : Cluster d e k) : J.K :=
  if i = ⟨none, none, ⟨(0,0), by simp⟩⟩ then 1 else 0

lemma press_blank (t) : press J (blank (d:=d) (e:=e) (k:=k) J) t = 1 := by
  apply J.incl.injective
  simp [pour,mix,blank,cluster,leaf]

lemma press_cost (hd : d ≤ J.d^2) (he : e ≤ J.d^2) (hk : k ≤ J.d^2)
    {x : FinEmb J.K q → Cluster d e k → J.K} {y : Cluster d e k → J.K} (t)
    (hy : ∀ i, Hit q N n (fun v => x v i) (blank J i) (y i))
    (unit : ∀ v : FinEmb J.K q, ‖v (press J y t)‖ = 1) :
    (pallet J q N n k).Cost (press J y t) := by
  rintro (σ|⟨p,v⟩)
  · have := NeZero.ne J.d
    rw [pallet, Divisor.add_apply, arch_arch, Place.arch_abs, labor, press, map_sum,
      add_comm (fee ..), add_assoc, add_comm (fee ..),
      exp_add, exp_add, show (20:ℝ) = (20:ℕ) by norm_num, ←log_pow, exp_log (by positivity)]
    refine (norm_sum_le ..).trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (exp ((twine J k • J.reserve) (.arch σ)) * exp (fee J.K q N n)) (fun i _ => ?_)).trans ?_
    · rw [map_mul,norm_mul]
      exact mul_le_mul (cost J i t (.arch σ)) ((hy i).arch σ) (norm_nonneg _) (exp_pos _).le
    · rw [nsmul_eq_mul,Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Stave.count J hd he hk) (by positivity)
  · rw [pallet,Divisor.add_apply,arch_fin,zero_add,Place.fin_abs]
    by_cases h : p=q
    · subst p; rw [unit]
      exact one_le_exp (nsmul_nonneg J.reserve_nonneg _ _)
    rw [press,map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_pos _).le (fun i _ => ?_)
    rw [map_mul,norm_mul]
    have bound := cost J i t (.fin ⟨p,v⟩)
    rw [Place.fin_abs] at bound
    exact (mul_le_of_le_one_right (norm_nonneg _) ((hy i).bound (by unfold blank; split <;> simp) h v)).trans
      bound

lemma read_unit (test : J.Test q) (v : FinEmb J.K q)
    (i : Cluster d e k) (t) : ‖v (Stave.read J i t)‖ ≤ 1 := by
  have h := cost J i t (.fin ⟨q,v⟩)
  rw [nsmul_apply,J.reserve_fin,ite_eq_right test.1,smul_zero, exp_zero] at h
  exact h

lemma press_near (test : J.Test q) (v : FinEmb J.K q) (t)
    {x y : Cluster d e k → J.K} {a} (ha : 0 ≤ a)
    (near : ∀ i, ‖v (x i-y i)‖ ≤ a) :
    ‖v (press J x t - press J y t)‖ ≤ a := by
  simp only [press,←Finset.sum_sub_distrib,←mul_sub,map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha
    (fun i _ => by
      rw [map_mul,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (read_unit test v i t)).trans (near i))

lemma unit_move' (v : FinEmb J.K q) {x y}
    (hy : ‖v y‖ = 1) (near : ‖v (x-y)‖ < 1) :
    ‖v x‖ = 1 := by
  have a := IsUltrametricDist.norm_add_le_max (v (x-y)) (v y)
  have b := IsUltrametricDist.norm_add_le_max (v x) (-v (x-y))
  rw [←map_add,sub_add_cancel] at a
  rw [norm_neg,←map_neg,←map_add,show x + -(x-y)=y by ring] at b
  mist only [near,hy,a,b]

lemma unit_move (v : FinEmb J.K q) {x y} (hn : 0 < n)
    (hy : ‖v y‖ = 1) (near : ‖v (x-y)‖ ≤ err q n) :
    ‖v x‖ = 1 := by
  exact unit_move' v hy (near.trans_lt (err_lt hn))

lemma lift_press [PlaceAPI] (N : ℕ) (test : J.Test q) (hn : 0 < n)
    (hd : d ≤ J.d^2) (he : e ≤ J.d^2) (hk : k ≤ J.d^2)
    {x : FinEmb J.K q → Cluster d e k → J.K} (steady : Steady x)
    (unit : ∀ v : FinEmb J.K q, ∀ t, ‖v (press J (x v) t)‖ = 1) :
    ∃ y : Cluster d e k → J.K, (∀ t, Paged q N n k (press J y t)) ∧
      ∀ v : FinEmb J.K q, ∀ t, ‖v (press J y t - press J (x v) t)‖ ≤ err q n := by
  choose y hy using fun i => hit N n (fun v => x v i) (blank J i)
    (fun v w e => congrFun (steady v w e) i)
  have near v t := press_near test v t (err_nonneg n) (fun i => (hy i).aim v)
  have u v t := unit_move v hn (unit v t) (near v t)
  refine ⟨y, fun t => ⟨press_cost hd he hk t hy (u · t), (u · t),?_⟩, near⟩
  intro p test' h v
  by_cases eq : p=q
  · subst p; exact u v t
  have : Nonempty (Cluster d e k) := ⟨none, none, ⟨(0,0), by simp⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v (y i - blank J i)‖) Finset.univ_nonempty
  exact unit_move' v (by simp [press_blank]) ((press_near test' v t (norm_nonneg _) (fun i => hi i (by simp))).trans_lt
    ((hy i).recess p eq h v))

lemma steady_pick {X : Type*} (P : FinEmb J.K q → X → Prop)
    (stable : ∀ v w x, (∀ a, ‖v a‖ = ‖w a‖) → P v x → P w x)
    (exists_ : ∀ v, ∃ x, P v x) :
    ∃ x, Steady x ∧ ∀ v, P v (x v) := by
  refine ⟨fun v => (exists_ v).choose, fun v w e => ?_, fun v => (exists_ v).choose_spec⟩
  exact congrArg (fun p : {p : X → Prop // ∃ x, p x} => p.property.choose)
    (show (⟨_,exists_ v⟩:{p // ∃ x, p x}) = ⟨_,exists_ w⟩ from
      Subtype.ext (funext fun x => propext ⟨stable v w x e,stable w v x (fun a => (e a).symm)⟩))

abbrev site (test : J.Test q) (v : FinEmb J.K q) : Rain J := ⟨q,test,v⟩

def LocalPair (j n d e : ℕ) (v : FinEmb J.K q) (f : G×G → J.K)
    (p : (Cluster d e (16*n) → J.K) × (Cluster d e (j+16*n) → J.K)) :=
  (∀ i, ‖v (p.1 i)‖ ≤ 1) ∧ (∀ i, ‖v (q.val^j * p.2 i)‖ ≤ 1) ∧
    (∀ t, ‖v (press J p.1 t)‖ = 1) ∧
    ∀ t, ‖v (press J p.1 t * f t - press J p.2 t)‖ ≤ err q n

def Prepared (r : Rain J) (j n d e : ℕ) (f : G×G → J.K) : Prop :=
  (∀ t, ‖r.emb (f t)‖ = 1) ∧
    (r.quad (j+16*n)).Fr (d,e) (fun t => r.s^j * J.incl (f t))

lemma local_pair (test : J.Test q)
    (hn : 0 < n) (hd : d+2 < J.d^2) (he : e+2 < J.d^2) (hj : j+16*n ≤ J.d^2)
    {v f} (h : Prepared (site test v) j n d e f) :
    ∃ p, LocalPair j n (d+2) (e+2) v f p := by
  let r := site test v
  have eq a : r.p.v (J.incl a) = ‖v a‖ := congrArg _ (J.fin_incl v a)
  obtain ⟨x,y,xm,ym,xb,yb,xu,k⟩ := r.crease hn hd he hj (fun t => J.incl_mem _)
    (fun t => r.p.ble.mpr ((eq _).trans (h.1 _)).le) h.2
  have xr : J.incl ∘ J.read ∘ x = x := funext fun i => J.incl_read (xm i)
  have yr : J.incl ∘ J.read ∘ y = y := funext fun i => J.incl_read (ym i)
  refine ⟨⟨J.read ∘ x,J.read ∘ y⟩,?_,?_,?_,?_⟩
  all_goals dsimp
  all_goals intro t; rw [←eq]
  · rw [J.incl_read (xm _)]
    exact r.p.ble.mp (xb _)
  · rw [map_mul,map_pow,map_natCast,J.incl_read (ym _)]
    exact r.p.ble.mp (yb _)
  · rw [pour,xr]
    exact r.p.teq.mp (xu _)
  · rw [map_sub,map_mul,pour,pour,xr,yr]
    have bound : r.p.r (16*n) = err q n := by
      rw [Fog.r,zpow_mul,zpow_natCast]
      have : r.p.v r.p.s ^ (16:ℤ) = _ := r.size
      rw [this]
      rfl
    rw [←bound]
    exact k t

lemma merge_ineq (v : FinEmb J.K q) {a b x y z : J.K} {m : ℝ}
    (hx : ‖v (x-a)‖ ≤ m) (hy : ‖v (y-b)‖ ≤ m) (hz : ‖v z‖ = 1)
    (hab : ‖v (a*z-b)‖ ≤ m) :
    ‖v (x*z-y)‖ ≤ m := by
  rw [show x*z-y = (x-a)*z+(-(y-b)+(a*z-b)) by ring,map_add,map_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_
    ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ hab)))
  · rwa [map_mul,norm_mul,hz,mul_one]
  · rwa [map_neg,norm_neg]

theorem global_pair [PlaceAPI] (N : ℕ) (test : J.Test q)
    (hn : 0 < n) (hd : d+2 < J.d^2) (he : e+2 < J.d^2) (hj : j+16*n ≤ J.d^2)
    {f : FinEmb J.K q → G×G → J.K} (steady : Steady f)
    (pre : ∀ v, Prepared (site test v) j n d e (f v)) :
    ∃ x : Cluster (d+2) (e+2) (16*n) → J.K, ∃ y : Cluster (d+2) (e+2) (j+16*n) → J.K,
      (∀ t, Paged q N n (j+16*n) (press J x t)) ∧
      (∀ t, Paged q N n (j+16*n) (press J y t)) ∧
      ∀ (v : FinEmb J.K q) t, ‖v (press J x t * f v t - press J y t)‖ ≤ err q n := by
  obtain ⟨l,ls,l'⟩ := steady_pick (fun v => LocalPair j n (d+2) (e+2) v (f v))
    (by
      intro v w x eq
      unfold LocalPair
      simpa only [eq,steady v w eq] using id)
    (fun v => local_pair test hn hd he hj (pre v))
  have unit (v : FinEmb J.K q) t : ‖v (f v t)‖ = 1 := (pre v).1 t
  have yu (v : FinEmb J.K q) t : ‖v (press J (l v).2 t)‖ = 1 := by
    apply unit_move v hn (y:=press J (l v).1 t * f v t)
    · rw [map_mul,norm_mul,unit,(l' v).2.2.1,one_mul]
    · rw [←neg_sub,map_neg,norm_neg]
      exact (l' v).2.2.2 t
  obtain ⟨x,xc,xn⟩ := lift_press N test hn hd.le he.le (by omega)
    (x:=fun v => (l v).1) (fun v w e => congrArg _ (ls v w e))
    (fun v => (l' v).2.2.1)
  obtain ⟨y,yc,yn⟩ := lift_press N test hn hd.le he.le hj
    (fun v w e => congrArg _ (ls v w e)) yu
  exact ⟨x,y, fun t => (xc t).inc (by omega), yc,
    fun v t => merge_ineq v (xn v t) (yn v t) (unit ..) ((l' v).2.2.2 t)⟩

end Brew
end OAI.NumberTheory.RankCircuits.Crystal
