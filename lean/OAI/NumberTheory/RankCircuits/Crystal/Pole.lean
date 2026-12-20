module
public import OAI.NumberTheory.RankCircuits.EC.Factor
public import OAI.NumberTheory.RankCircuits.Crystal.Hull

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset

/-- EC grid and ambient points for poles. The latter will be a larger
prime-to-residue-characteristic torsion grid. -/
structure Sheet where
  M : ℕ
  T : Theta
  p : Fog
  L : AddSubgroup Pt
  inc : grid M ≤ L

namespace Sheet
variable (s : Sheet)

@[ext]
structure Pole where
  val : Pt
  mem : val ∈ s.L
  outer : val ∉ grid s.M

abbrev G := Grid s.M
abbrev Basket := Multiset s.Pole

def X (a : s.Pole) (t : s.G) := s.T.x (t.val + a.val)
def Y (a : s.Pole) (t : s.G) := s.T.y (t.val + a.val)
def η (a : s.Pole) (t : s.G) := s.T.zeta (t.val + a.val)

variable {s}

def Pole.u (a : s.Pole) : Z := a.val.up

@[simp] theorem Pole.pr_u (a : s.Pole) : pr a.u = a.val := pr_up _

def label (A : s.Basket) : Z := (A.map Pole.u).sum
def den (A : s.Basket) (x : Z) : ℂ := (A.map fun a => s.T.psi a.u x).prod

@[simp] theorem den_zero (x) : den (s:=s) 0 x = 1 := by simp [den]
@[simp] theorem den_add (A B : s.Basket) (x) : den (A+B) x = den A x * den B x := by simp [den]
@[simp] theorem den_cons (a : s.Pole) (A) (x) :
    den (a ::ₘ A) x = s.T.psi a.u x * den A x := by simp [den]
@[simp] theorem den_single (a : s.Pole) (x) : den ({a} : s.Basket) x = s.T.psi a.u x := by simp [den]
@[simp] theorem den_repl (a : s.Pole) (n) (x) :
    den (replicate n a) x = s.T.psi a.u x ^ n := by simp [den]

@[simp] theorem label_zero : label (s:=s) 0 = 0 := by simp [label]
@[simp] theorem label_add (A B : s.Basket) : label (A+B) = label A + label B := by simp [label]
@[simp] theorem label_cons (a : s.Pole) (A) : label (a ::ₘ A) = a.u + label A := by simp [label]
@[simp] theorem label_single (a : s.Pole) : label {a} = a.u := by simp [label]
@[simp] theorem label_repl (a : s.Pole) (n) :
    label (replicate n a) = n • a.u := by simp [label]

theorem label_mem (A : s.Basket) : pr (label A) ∈ s.L := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ih => simpa using s.L.add_mem a.mem ih

theorem sec_den (A : s.Basket) : s.T.Sec (card A) (label A) (den A) := by
  induction A using Multiset.induction_on with
  | empty => simpa using (s.T.sec_const 1).congr (fun x => (den_zero (s:=s) x).symm)
  | @cons a A ih =>
    exact (((s.T.sec_psi a.u).mul ih).adjust (by simp [add_comm]) (by simp)).congr
      fun x => (den_cons a A x).symm

theorem Pole.avoids (a : s.Pole) (t : s.G) : t.val + a.val ≠ 0 := by
  intro h; apply a.outer; rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem t.property

theorem den_ne (A : s.Basket) (t : s.G) : den A t.val.up ≠ 0 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons a A ih => exact den_cons a A _ ▸ mul_ne_zero (by simp [a.avoids]) ih

variable {A B : s.Basket} {a b : s.Pole} {f g : s.G → ℂ} {F H : Z → ℂ}

structure Covers (A : s.Basket) (f : s.G → ℂ) (F : Z → ℂ) : Prop where
  sec : s.T.Sec (card A) (label A) F
  eq : ∀ t, F t.val.up = f t * den A t.val.up

def Mer (A : s.Basket) (f : s.G → ℂ) := ∃ F, Covers A f F

theorem covers_den (A : s.Basket) : Covers A 1 (den A) :=
  ⟨sec_den _, fun _ => (one_mul _).symm⟩

namespace Covers

theorem add (hf : Covers A f F) (hg : Covers A g H) :
    Covers A (f+g) (F+H) :=
  ⟨hf.sec.add hg.sec, fun t => by simp only [Pi.add_apply,hf.eq,hg.eq,add_mul]⟩

theorem sub (hf : Covers A f F) (hg : Covers A g H) :
    Covers A (f-g) (F-H) :=
  ⟨hf.sec.sub hg.sec, fun t => by simp only [Pi.sub_apply,hf.eq,hg.eq,sub_mul]⟩

theorem smul (hf : Covers A f F) (c : ℂ) : Covers A (c • f) (c • F) :=
  ⟨hf.sec.const_mul c, fun t => by simp [hf.eq,mul_assoc]⟩

theorem mul (hf : Covers A f F) (hg : Covers B g H) :
    Covers (A+B) (f*g) (F*H) :=
  ⟨(hf.sec.mul hg.sec).adjust (by simp) (by simp), fun t => by
    simp only [Pi.mul_apply,hf.eq,hg.eq,den_add]
    exact mul_mul_mul_comm ..⟩

theorem inflate (hf : Covers A f F) (B) :
    Covers (A+B) f (F * den B) := by simpa using hf.mul (covers_den B)

theorem shave (hf : Covers (a ::ₘ A) f F) (h : F (-a.u) = 0) : Mer A f := by
  obtain ⟨g,hg,eq⟩ := hf.sec.divide_psi h
  refine ⟨_, hg.adjust (by simp) (by simp), fun t => ?_⟩
  have e := hf.eq t
  rw [eq, den_cons, mul_left_comm (f _)] at e
  exact mul_left_cancel₀ (by simp [a.avoids]) e

theorem at_single (hf : Covers {a} f F) : Mer 0 f := by
  have : s.T.Sec 1 a.u F := by simpa using hf.sec
  exact hf.shave this.zero_of_one

end Covers

theorem mer_one : Mer A 1 := ⟨_,covers_den _⟩

namespace Mer

theorem inflate (hf : Mer A f) (h : A ≤ B) : Mer B f := by
  obtain ⟨F,hf⟩ := hf
  obtain ⟨C,rfl⟩ := exists_add_of_le h
  exact ⟨_,hf.inflate C⟩

theorem add (hf : Mer A f) (hg : Mer A g) : Mer A (f+g) :=
  let ⟨_,hf⟩ := hf; let ⟨_,hg⟩ := hg; ⟨_,hf.add hg⟩
theorem sub (hf : Mer A f) (hg : Mer A g) : Mer A (f-g) :=
  let ⟨_,hf⟩ := hf; let ⟨_,hg⟩ := hg; ⟨_,hf.sub hg⟩
theorem smul (hf : Mer A f) (c : ℂ) : Mer A (c • f) :=
  let ⟨_,hf⟩ := hf; ⟨_,hf.smul c⟩
theorem neg (hf : Mer A f) : Mer A (-f) := by simpa using hf.smul (-1)
theorem mul (hf : Mer A f) (hg : Mer B g) : Mer (A+B) (f*g) :=
  let ⟨_,hf⟩ := hf; let ⟨_,hg⟩ := hg; ⟨_,hf.mul hg⟩
theorem pow (hf : Mer A f) (n : ℕ) : Mer (n • A) (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact mer_one
  | succ n ih => rw [pow_succ,succ_nsmul]; exact ih.mul hf
theorem single (hf : Mer {a} f) : Mer 0 f := let ⟨_,hf⟩ := hf; hf.at_single
theorem const (hf : Mer 0 f) (x y) : f x = f y := by
  obtain ⟨F,hf⟩ := hf
  have h : s.T.Sec 0 0 F := by simpa using hf.sec
  simpa [hf.eq] using h.constant x.val.up y.val.up
end Mer

theorem mer_zero : Mer A 0 := by simpa using (mer_one (A:=A)).smul 0

structure Mild (A : s.Basket) (f : s.G → ℂ) : Prop where
  mer : Mer A f
  bd : ∀ t, s.p.B 0 (f t)

theorem Mild.inflate (hf : Mild A f) (h : A ≤ B) : Mild B f := ⟨hf.mer.inflate h, hf.bd⟩
theorem mild_one : Mild A 1 := ⟨mer_one, fun _ => s.p.b1⟩
theorem mild_zero : Mild A 0 := ⟨mer_zero, fun _ => s.p.b0 _⟩
theorem Mild.add (hf : Mild A f) (hg : Mild A g) : Mild A (f+g) :=
  ⟨hf.mer.add hg.mer,fun t => (hf.bd t).add (hg.bd t)⟩
theorem Mild.smul (hf : Mild A f) {c} (hc : s.p.B 0 c) : Mild A (c • f) :=
  ⟨hf.mer.smul _, fun t => hc.lmul (hf.bd t)⟩
theorem Mild.neg (hf : Mild A f) : Mild A (-f) := ⟨hf.mer.neg, fun t => (hf.bd t).neg⟩
theorem Mild.sub (hf : Mild A f) (hg : Mild A g) : Mild A (f-g) :=
  ⟨hf.mer.sub hg.mer,fun t => (hf.bd t).sub (hg.bd t)⟩
theorem Mild.mul (hf : Mild A f) (hg : Mild B g) : Mild (A+B) (f*g) :=
  ⟨hf.mer.mul hg.mer,fun t => (hf.bd t).lmul (hg.bd t)⟩
theorem Mild.pow (hf : Mild A f) (n : ℕ) : Mild (n • A) (f^n) :=
  ⟨hf.mer.pow _,fun t => (hf.bd t).pow₀ _⟩

theorem mild_const {c} (hc : s.p.B 0 c) : Mild A (fun _ => c) := by
  rw [show (fun _ : s.G => c) = c • (1 : s.G → ℂ) from funext fun _ => (mul_one c).symm]
  exact mild_one.smul hc

def linear (A : s.Basket) : Series s.p s.G ℕ where
  At d := Mild (d • A)
  valid h := Mild.bd h
  inflate h de := h.inflate (nsmul_le_nsmul_left (zero_le _) de)
  addAt := Mild.add
  mulAt := by intros; rw [add_nsmul]; apply Mild.mul <;> assumption
  constAt := mild_const

def Approx (n : ℕ) (A : s.Basket) (f : s.G → ℂ) : Prop :=
  ∃ g, Mild A g ∧ ∀ t, s.p.Same n (f t) (g t)
variable {n : ℕ}
theorem Mild.approx (hf : Mild A f) : Approx n A f := ⟨_, hf, fun _ => .refl _⟩

theorem linear_at {d} : ((linear A).soft n).At d f ↔ Approx n (d • A) f := .rfl

namespace Approx

theorem bd (hf : Approx n A f) (t) : s.p.B 0 (f t) :=
  let ⟨_, h,v⟩ := hf; (v t).bound (h.bd t) (by omega)
theorem inflate (hf : Approx n A f) (h : A ≤ B) : Approx n B f :=
  let ⟨_, hf,v⟩ := hf; ⟨_,hf.inflate h,v⟩
theorem haze {m} (hf : Approx n A f) (h : m ≤ n) : Approx m A f :=
  let ⟨_, hf,v⟩ := hf; ⟨_,hf,fun t => (v t).mono (by omega)⟩
theorem near (hf : Approx n A f) (h : ∀ t, s.p.Same n (g t) (f t)) : Approx n A g :=
  let ⟨_, hf,v⟩ := hf; ⟨_,hf,fun t => (h t).trans (v t)⟩

theorem add (hf : Approx n A f) (hg : Approx n A g) : Approx n A (f+g) :=
  let ⟨_,hf,v⟩ := hf; let ⟨_,hg,w⟩ := hg; ⟨_,hf.add hg,fun t => (v t).add (w t)⟩
theorem sub (hf : Approx n A f) (hg : Approx n A g) : Approx n A (f-g) :=
  let ⟨_,hf,v⟩ := hf; let ⟨_,hg,w⟩ := hg; ⟨_,hf.sub hg,fun t => (v t).sub (w t)⟩
theorem neg (hf : Approx n A f) : Approx n A (-f) :=
  let ⟨_,hf,v⟩ := hf; ⟨_,hf.neg,fun t => (v t).neg⟩

theorem smul {c} (hf : Approx n A f) (hc : s.p.B 0 c) : Approx n A (c • f) :=
  let ⟨_,hf,v⟩ := hf; ⟨_,hf.smul hc,fun t => hc.same (v t)⟩
/-- Scaling by a constant (possibly with loss of precision). -/
theorem scale {c i} {m : ℕ} (hf : Approx n A f) (hc : s.p.B i c) (cost : (m : ℤ) ≤ i+n)
    (bd : ∀ t, s.p.B 0 (c*f t)) : Approx (m : ℕ) A (c • f) := by
  obtain ⟨g,h,v⟩ := hf
  have near (t) : s.p.Same m (c*f t) (c*g t) := by
    rw [Fog.Same, ←mul_sub]
    exact (hc.mul (v t)).mono cost
  exact ⟨_, ⟨h.mer.smul c, fun t => (near t).symm.bound (bd t) (by omega)⟩,near⟩
theorem mul (hf : Approx n A f) (hg : Approx n B g) : Approx n (A+B) (f*g) :=
  have b := hg.bd
  let ⟨_,hf,v⟩ := hf; let ⟨_,hg,w⟩ := hg
  ⟨_,hf.mul hg,fun t => (v t).prod (w t) (hf.bd t) (b t)⟩
theorem const (hf : Approx n 0 f) (x y) : s.p.Same n (f x) (f y) := by
  obtain ⟨g,h,v⟩ := hf
  refine (v x).trans ?_
  rw [h.mer.const x y]
  exact (v y).symm

end Approx

/-- A function attaining full pole order at a (detected modulo
the maximal ideal). -/
structure Peak (A : s.Basket) (a : s.Pole) (f : s.G → ℂ) : Prop where
  exists_covers : ∃ F, Covers A f F ∧ s.p.Tight 0 (F (-a.u))
  bd : ∀ t, s.p.B 0 (f t)

theorem Peak.mild (hf : Peak A a f) : Mild A f :=
  let ⟨_, h,_⟩ := hf.exists_covers; ⟨⟨_,h⟩,hf.bd⟩
theorem Peak.mul (hf : Peak A a f) (hg : Peak B a g) : Peak (A+B) a (f*g) :=
  let ⟨_,h,v⟩ := hf.exists_covers; let ⟨_,k,w⟩ := hg.exists_covers
  ⟨⟨_, h.mul k,v.mul₀ w⟩, fun t => (hf.bd t).lmul (hg.bd t)⟩
theorem peak_one : Peak 0 a 1 :=
  ⟨⟨_, covers_den _,by rw [den_zero]; exact s.p.t1⟩, fun _ => s.p.b1⟩
theorem Peak.pow (hf : Peak A a f) (n : ℕ) : Peak (n • A) a (f^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; exact peak_one
  | succ n ih => rw [succ_nsmul,pow_succ]; exact ih.mul hf

/-- Conditions at good reduction on residue-separated torsion. -/
class Clean (s : Sheet) : Prop where
  psi : ∀ x z, pr x ∈ s.L → pr z ∈ s.L → pr x + pr z ≠ 0 →
    s.p.Tight 0 (s.T.psi z x)
  max : ∀ {d z F}, s.T.Sec d z F → d < (s.M^2 : ℕ) →
    ∀ {i}, (∀ t : s.G, s.p.B i (F t.val.up)) → ∀ x, pr x ∈ s.L → s.p.B i (F x)
  eta : ∀ a t, s.p.B 0 (s.η a t)
  zeta : ∀ a b, a ≠ b → Peak {a,b} a (s.η a - s.η b)
  x : ∀ a, Peak (replicate 2 a) a (s.X a)
  y : ∀ a, Peak (replicate 3 a) a (s.Y a)

variable [Clean s]

theorem den_grid (A : s.Basket) (t : s.G) : s.p.Tight 0 (den A t.val.up) := by
  induction A using Multiset.induction_on with
  | empty => rw [den_zero]; exact s.p.t1
  | @cons a A ih =>
    rw [den_cons]
    exact (Clean.psi _ _ (by simpa using s.inc t.property)
      (by simpa using a.mem) (by simpa using a.avoids t)).mul₀ ih

theorem den_at (ha : a ∉ A) : s.p.Tight 0 (den A (-a.u)) := by
  induction A using Multiset.induction_on with
  | empty => rw [den_zero]; exact s.p.t1
  | @cons b A ih =>
    simp only [mem_cons, not_or] at ha
    rw [den_cons]
    refine (Clean.psi _ _ (by simpa using a.mem) (by simpa using b.mem) ?_).mul₀ (ih ha.2)
    simpa [neg_add_eq_zero] using (fun h => ha.1 (Pole.ext h) : a.val ≠ b.val)

theorem Covers.bound (hf : Covers A f F) (d : card A < s.M^2)
    {i} (bd : ∀ t, s.p.B i (f t)) (x) (hx : pr x ∈ s.L) : s.p.B i (F x) :=
  Clean.max hf.sec (by exact_mod_cast d)
    (fun t => by rw [hf.eq]; exact (bd t).rmul (den_grid _ _).down) x hx

theorem Peak.inflate (hf : Peak A a f) (ha : a ∉ B) : Peak (A+B) a f :=
  let ⟨_,h,v⟩ := hf.exists_covers
  ⟨⟨_,h.inflate _,v.mul₀ (den_at ha)⟩,hf.bd⟩

theorem Mild.peel (hf : Mild (a ::ₘ A) f) (hg : Peak (a ::ₘ A) a g)
    (d : card (a ::ₘ A) < s.M^2) :
    ∃ c, s.p.B 0 c ∧ Mild A (f - c • g) := by
  obtain ⟨F,hF⟩ := hf.mer
  obtain ⟨H,hH,v⟩ := hg.exists_covers
  have b := (hF.bound d hf.bd (-a.u) (by simpa using a.mem)).div₀ v
  exact ⟨_,b, (hF.sub (hH.smul _)).shave (by simp [v.ne]),
    (hf.sub (hg.mild.smul b)).bd⟩

theorem Approx.peel (hf : Approx n (a ::ₘ A) f) (hg : Peak (a ::ₘ A) a g)
    (hh : Approx n B f) (ha : a ∉ B) (d : card (a ::ₘ A) + card B < s.M^2) :
    Approx n A f := by
  obtain ⟨u,⟨⟨F,hF⟩,ub⟩,hu⟩ := hf
  obtain ⟨k,⟨⟨K,hK⟩,_⟩,hk⟩ := hh
  obtain ⟨H,hH,v⟩ := hg.exists_covers
  have kh := hK.inflate (a ::ₘ A)
  rw [add_comm] at kh
  have ker := ((hF.inflate B).sub kh).bound (by rwa [card_add])
    (fun t => (hu t).symm.trans (hk t)) (-a.u) (by simpa using a.mem)
  have van : s.T.psi a.u (-a.u) = 0 := by simp
  have small : s.p.B n (F (-a.u)) := by
    simpa [van,(den_at ha).ne] using ker.div₀ (den_at ha)
  let c := F (-a.u) / H (-a.u)
  have low (t) : s.p.B n ((c • g) t) := (small.div₀ v).rmul (hg.bd t)
  refine ⟨u - c • g, ⟨(hF.sub (hH.smul _)).shave (by simp [c,v.ne]),
    fun t => (ub t).sub ((low t).mono (by omega))⟩, fun t => (hu t).trans ?_⟩
  rw [Pi.sub_apply,Fog.Same,sub_sub_cancel]; exact low t

theorem mild_zeta (a b : s.Pole) : Mild {a,b} (s.η a - s.η b) := by
  rcases ne_or_eq a b with h|rfl
  · exact (Clean.zeta _ _ h).mild
  rw [sub_self]; exact mild_zero

theorem mild_zeta_mem (ha : a ∈ A) (hb : b ∈ A) : Mild A (s.η a - s.η b) := by
  rcases eq_or_ne a b with rfl|h
  · rw [sub_self]; exact mild_zero
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem ha
  exact (mild_zeta _ _).inflate
    (cons_le_cons _ (singleton_le.mpr ((mem_cons.mp hb).resolve_left (Ne.symm h))))

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
