module

public import OAI.NumberTheory.Transcendence.Modularity.CM.Pair

/-!
# Binary theta on periodic regions

Reduce to finitely many unary pairs by rational diagonalization and lattice
partitioning (similar to PadicLogarithms.Gross.Quadratic.Forms).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Filter
open scoped MatrixGroups
open PadicLogarithms.Gross.Quadratic.Theta UpperHalfPlane

open ModularForm

namespace Orbit

variable {f g : ℍ → ℂ}

lemma zero : Orbit 0 where
  finite := by simp
  zero_at γ := by rw [SlashAction.zero_slash]; exact tendsto_const_nhds

lemma add (hf : Orbit f) (hg : Orbit g) : Orbit (f+g) where
  finite := by
    apply (hf.finite.image2 (·+·) hg.finite).subset
    rintro _ ⟨γ,rfl⟩
    dsimp only
    rw [SlashAction.add_slash]
    exact ⟨_,Set.mem_range_self γ,_,Set.mem_range_self γ,rfl⟩
  zero_at γ := by
    rw [SlashAction.add_slash]
    exact ZeroAtFilter.add (hf.zero_at γ) (hg.zero_at γ)

lemma smul (hf : Orbit f) (c : ℂ) : Orbit (c • f) where
  finite := by
    apply (hf.finite.image (c • ·)).subset
    rintro _ ⟨γ,rfl⟩
    exact ⟨_,Set.mem_range_self γ,(SL_smul_slash ..).symm⟩
  zero_at γ := by
    rw [SL_smul_slash]
    have h := Tendsto.const_mul c (hf.zero_at γ)
    rw [mul_zero] at h
    exact h

end Orbit

variable {X Y : Type*}

def Rolls (F : X → ℍ → ℂ) : Prop :=
  ∃ f : ℍ → ℂ, Orbit f ∧ ∀ z, HasSum (fun x => F x z) (f z)

namespace Rolls

variable {F G : X → ℍ → ℂ}

lemma zero : Rolls (0 : X → ℍ → ℂ) := ⟨0,Orbit.zero,fun _ => hasSum_zero⟩

lemma congr (hf : Rolls F) (h : ∀ x z, G x z = F x z) : Rolls G :=
  (show G = F from funext fun x => funext (h x)) ▸ hf

lemma add (hf : Rolls F) (hg : Rolls G) : Rolls (F+G) := by
  obtain ⟨f,of',sf⟩ := hf
  obtain ⟨g,og,sg⟩ := hg
  exact ⟨_,of'.add og, fun z => (sf z).add (sg z)⟩

lemma smul (hf : Rolls F) (c : ℂ) : Rolls (c • F) := by
  obtain ⟨f,of',sf⟩ := hf
  exact ⟨_,of'.smul c,fun z => (sf z).mul_left c⟩

lemma sum {I : Type*} (s : Finset I) (H : I → X → ℍ → ℂ) (h : ∀ i, Rolls (H i)) :
    Rolls (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i _ hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma comp_iff (g : Y → X) (inj : Function.Injective g)
    (off : ∀ x ∉ Set.range g, ∀ z, F x z = 0) :
    Rolls (fun y => F (g y)) ↔ Rolls F :=
  exists_congr (fun _ => and_congr_right (fun _ => forall_congr' (fun z =>
    inj.hasSum_iff (f := fun x => F x z) (fun x hx => off x hx z))))

lemma equiv (g : Y ≃ X) :
    Rolls F ↔ Rolls (fun y => F (g y)) :=
  (comp_iff g g.injective (fun x hx => (hx (g.surjective x)).elim)).symm

lemma fibers {I : Type*} (u : X → I) {s : Set I} (fin : s.Finite)
    (off : ∀ x, u x ∉ s → ∀ z, F x z = 0)
    (h : ∀ i : I, Rolls ((u ⁻¹' {i}).indicator F)) : Rolls F := by
  classical
  refine (sum fin.toFinset _ h).congr (fun x z => ?_)
  by_cases hx : u x ∈ s <;> simp [Finset.sum_apply, Set.indicator, ite_apply, hx]
  exact off x hx z

lemma fiber {I : Type*} {u : X → I} {i : I} (g : Y → X) (inj : Function.Injective g)
    (reach : ∀ x, x ∈ Set.range g ↔ u x = i)
    (h : Rolls (fun y => F (g y))) : Rolls ((u ⁻¹' {i}).indicator F) := by
  apply (comp_iff g inj ?_).mp
  · exact h.congr (fun y z => by simp [(reach _).mp (Set.mem_range_self y)])
  · intro x hx z; simp [mt (reach x).mpr hx]

end Rolls

namespace Binary

abbrev C := AddCircle (1:ℚ)

lemma coset (x y : ℚ) :
    (x : C) = (y : C) ↔ ∃ n : ℤ, n + y = x := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul, eq_sub_iff_add_eq]

abbrev V := ℚ × ℚ

/-- Second differences force an integer scale; first differences give finiteness. -/
lemma discrete {S : Set V} {Q : V → ℚ} (hne : S.Nonempty)
    (hq : ∀ x ∈ S, ∃ n : ℤ, Q x = n)
    (v : V) (hv : Function.Periodic (· ∈ S) v)
    {a : ℚ} (ha : 0 < a)
    (l : V → ℚ)
    (second : ∀ x, Q (x+v) + Q (x-v) - 2*Q x = 2*a)
    (first : ∀ x, Q (x+v) - Q (x-v) = 4*a*l x) :
    (∃ p : ℕ, 0 < p ∧ 2*a = p) ∧ ((fun x => (l x : C)) '' S).Finite := by
  have hp (x) (hx : x ∈ S) : x + v ∈ S := (hv x).mpr hx
  have hn (x) (hx : x ∈ S) : x - v ∈ S := (hv (x-v)).mp (by rwa [sub_add_cancel])

  obtain ⟨p,pp,e⟩ : ∃ p : ℕ, 0 < p ∧ 2*a = p := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,hi⟩ := hq _ (hp x hx)
    obtain ⟨j,hj⟩ := hq _ (hn x hx)
    obtain ⟨k,hk⟩ := hq _ hx
    generalize he : i + j - 2*k = n
    have e : 2*a = n := by rw [← second x,hi,hj,hk,← he]; push_cast; rfl
    have pos : 0 < n := by exact_mod_cast (show (0:ℚ) < n from e ▸ by positivity)
    lift n to ℕ using pos.le
    exact ⟨n,by omega,by simpa using e⟩
  refine ⟨⟨p,pp,e⟩,(AddCircle.finite_torsion (1:ℚ) (show 0 < 2*p by positivity)).subset ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := hq _ (hp x hx)
  obtain ⟨j,hj⟩ := hq _ (hn x hx)
  change (2*p) • (l x : C) = 0
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨i-j, ?_⟩
  rw [zsmul_eq_mul,nsmul_eq_mul]
  push_cast
  rw [← e,mul_one,← hi,← hj,first]
  ring

def shift (x : V) (n : ℤ × ℤ) : V := (n.1 + x.1,n.2 + x.2)

def u (x : V) : C × C := (x.1,x.2)

lemma shift_inj (x) : Function.Injective (shift x) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩
  simp [shift]

lemma shift_range (x y) : y ∈ Set.range (shift x) ↔ u y = u x := by
  simp [shift,u,coset,Prod.ext_iff]

lemma shift_mem {S : Set V} (h1 : Function.Periodic (· ∈ S) (1,0))
    (h2 : Function.Periodic (· ∈ S) (0,1)) (x : V) (n : ℤ × ℤ) :
    shift x n ∈ S ↔ x ∈ S := by
  have : shift x n = x + n.1 • ((1,0) : V) + n.2 • ((0,1) : V) := by
    ext <;> simp [shift,add_comm]
  rw [this]
  exact Iff.of_eq ((h2.zsmul _ _).trans (h1.zsmul _ _))

variable {p q : ℕ}

def pairTerm (p q : ℕ) (a b : ℚ) (n : ℤ × ℤ) (z : ℍ) :=
  Θ.term 1 a 0 (p * (z:ℂ)) n.1 * Θ.term 0 b 0 (q * (z:ℂ)) n.2

lemma rolls_pair (hp : 0 < p) (hq : 0 < q) (a b : ℚ) : Rolls (pairTerm p q a b) := by
  refine ⟨_, Θ.orbit_pair hp hq a b, fun z => ?_⟩
  have l := Θ.hasSum le_rfl a 0 (scale_im z.im_pos hp)
  have r := Θ.hasSum (Nat.zero_le _) b 0 (scale_im z.im_pos hq)
  exact l.mul r (l.summable.norm.mul_norm r.summable.norm).of_norm

def series (S : Set X) (Q : X → ℚ) (L : X → ℂ) : X → ℍ → ℂ :=
  S.indicator (fun x z => L x * e (Q x * (z:ℂ)))

lemma diagonal (S : Set V) (Q : V → ℚ) (L : V → ℂ)
    (h1 : Function.Periodic (· ∈ S) (1,0)) (h2 : Function.Periodic (· ∈ S) (0,1))
    (hint : ∀ x ∈ S, ∃ n : ℤ, Q x = n)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (diag : ∀ x, Q x = a*x.1^2+b*x.2^2)
    (A B : ℂ) (lin : ∀ x, L x = A*x.1 + B*x.2) :
    Rolls (series S Q L) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact Rolls.zero.congr (by simp [series])
  obtain ⟨⟨p,hp,pe⟩,fp⟩ := discrete hne hint _ h1 ha Prod.fst
    (fun _ => by simp [diag]; ring) (fun _ => by simp [diag]; ring)
  obtain ⟨⟨q,hq,qe⟩,fq⟩ := discrete hne hint _ h2 hb Prod.snd
    (fun _ => by simp [diag]; ring) (fun _ => by simp [diag]; ring)
  apply Rolls.fibers u (fp.prod fq)
  · intro x hx z
    have : x ∉ S := fun h => hx ⟨⟨x,h,rfl⟩,⟨x,h,rfl⟩⟩
    simp [series,this]
  intro i
  by_cases h : i ∈ u '' S
  swap
  · apply Rolls.zero.congr
    intro x z
    by_cases hx : u x = i
    · have : x ∉ S := fun hh => h ⟨x,hh,hx⟩
      simp [hx,series,this]
    · simp [hx]
  obtain ⟨x,hx,rfl⟩ := h
  apply Rolls.fiber (shift x) (shift_inj x) (shift_range x)
  have right := (Rolls.equiv (Equiv.prodComm ..)).mp (rolls_pair hq hp x.2 x.1)
  apply (((rolls_pair hp hq x.1 x.2).smul A).add (right.smul B)).congr
  intro n z
  have hs : shift x n ∈ S := (shift_mem h1 h2 _ _).mpr hx
  have ee :
      e (Q (shift x n) * (z:ℂ)) =
        e ((n.1+(x.1:ℂ))^2 / 2 * (p*(z:ℂ))) * e ((n.2+(x.2:ℂ))^2 / 2 * (q*(z:ℂ))) := by
    rw [diag,← e.map_add_eq_mul]
    congr 1
    simp [shift]
    rw [show (p:ℂ) = 2*a by exact_mod_cast pe.symm, show (q:ℂ) = 2*b by exact_mod_cast qe.symm]
    ring
  rw [series, Set.indicator_of_mem hs, ee, lin]
  simp [pairTerm, shift, Θ.term]
  ring

lemma of_basis [AddCommGroup X] [Module ℚ X] (rk : Module.finrank ℚ X = 2)
    (S : Set X) (Q : X → ℚ) (L : X →ₗ[ℚ] ℂ)
    (per : ∀ y, ∃ m : ℤ, m ≠ 0 ∧ ∀ x, x + m • y ∈ S ↔ x ∈ S)
    (hint : ∀ x ∈ S, ∃ n : ℤ, Q x = n)
    (s t : X) {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (diag : ∀ x y : ℚ, Q (x • s + y • t) = a*x^2+b*y^2) :
    Rolls (series S Q L) := by
  obtain ⟨m,hm,pm⟩ := per s
  obtain ⟨n,hn,pn⟩ := per t
  let f : V →ₗ[ℚ] X := {
    toFun x := x.1 • m • s + x.2 • n • t
    map_add' := by intros; simp [add_smul]; abel
    map_smul' := by intros; simp [smul_add,mul_smul]
  }
  have d (x : V) : Q (f x) = (a*m^2) * x.1^2 + (b*n^2) * x.2^2 := by
    change Q (_ + _) = _
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ n, ← mul_smul, ← mul_smul, diag]
    ring
  have h1 : 0 < a * m^2 := by positivity
  have h2 : 0 < b * n^2 := by positivity
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have z : Q 0 = 0 := by simpa using diag 0 0
    have r := d x
    rw [hx,z, eq_comm, add_eq_zero_iff_of_nonneg
      (mul_nonneg h1.le (sq_nonneg _)) (mul_nonneg h2.le (sq_nonneg _))] at r
    rw [mul_eq_zero_iff_left h1.ne', mul_eq_zero_iff_left h2.ne', sq_eq_zero_iff, sq_eq_zero_iff] at r
    exact Prod.ext r.1 r.2
  have := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℚ X)
  have sur := (f.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [V,rk,Module.finrank_prod])).mp inj
  apply (Rolls.equiv (Equiv.ofBijective f ⟨inj,sur⟩)).mpr
  change Rolls (series (f ⁻¹' S) (Q ∘ f) (L ∘ f))
  refine diagonal _ _ _ ?_ ?_ (fun _ => hint _) h1 h2 d (L (m • s)) (L (n • t)) ?_
  · intro x; apply propext
    dsimp only
    rw [Set.mem_preimage,map_add, show f (1,0) = m • s by simp [f],pm]; rfl
  · intro x; apply propext
    dsimp only
    rw [Set.mem_preimage,map_add, show f (0,1) = n • t by simp [f],pn]; rfl
  · intro x
    simp [f,mul_comm,Rat.smul_def]

end Binary
end OAI.NumberTheory.Transcendence.Modularity.CM
