module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Values

/-!
# Scalar subgroup and maximal weights
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module FRep
variable {k G I J : Type} [Field k] [Group G] {X Y : FRep k G}
  {a : I → G} {χ : I → k} {P : (I → k) → Prop}

variable {s : G} {T : Subgroup G}

/-- Subgroup fixing all eigenlines. -/
def scalar (X : FRep k G) (s : G) : Subgroup G where
  carrier := {g | ∀ (x : k) (v : X), X.ρ s v = x • v → ∃ y : k, X.ρ g v = y • v}
  one_mem' := fun _ _ _ => ⟨1,by simp⟩
  mul_mem' := by
    intro a b ha hb x v hv
    obtain ⟨p,hp⟩ := ha x v hv
    obtain ⟨q,hq⟩ := hb x v hv
    exact ⟨q*p,by rw [map_mul, End.mul_apply, hq, map_smul, hp, smul_smul]⟩
  inv_mem' := by
    intro a ha x v hv
    obtain ⟨p,hp⟩ := ha x v hv
    have z := X.ρ.inv_self_apply a v
    rw [hp,map_smul] at z
    refine ⟨p⁻¹, ?_⟩
    by_cases n : p = 0
    · rw [n,zero_smul] at z
      rw [← z,map_zero,smul_zero]
    exact (eq_inv_smul_iff₀ n).mpr z

theorem scalar_self : s ∈ scalar X s :=
  fun x _ hv => ⟨x,hv⟩

theorem scalar_split (hs : Split X (fun _ : Unit => s)) (le : T ≤ scalar X s) :
    Split X T.subtype := by
  obtain ⟨J,b,w,h,_⟩ := hs
  choose u e using fun j (t : T) => le t.property _ _ (h j ())
  exact ⟨_,b,u,e,fun _ => trivial⟩

/-- Individual eigenvalues identified with joint weights, with the same spaces. -/
def Aligned (X : FRep k G) (s : G) (T : Subgroup G) : Prop :=
  ∃ e : values X s ≃ weights X T.subtype,
    ∀ x v, X.ρ s v = x.val • v ↔ ∀ t, X.ρ (T.subtype t) v = (e x).val t • v

theorem Aligned.card (h : Aligned X s T) :
    Nat.card (values X s) = Nat.card (weights X T.subtype) :=
  Nat.card_congr h.choose

theorem Aligned.le (h : Aligned X s T) : T ≤ scalar X s := by
  obtain ⟨e,p⟩ := h
  intro t ht x v hv
  by_cases n : v = 0
  · exact ⟨0,by simp [n]⟩
  have hx := mem_values.mpr ⟨_,n,hv⟩
  exact ⟨_,(p ⟨x,hx⟩ _).mp hv ⟨t,ht⟩⟩

theorem Diag.eig {b : Basis J k X} {w : J → I → k} (d : Diag X a b w) (i : I)
    {v : X} {x} (p : ∀ j, b.coord j v ≠ 0 → w j i = x) :
    X.ρ (a i) v = x • v := by
  apply b.repr.injective
  ext j
  change b.coord j _ = b.coord j _
  rw [d.coord, map_smul, smul_eq_mul]
  by_cases n : b.coord j v = 0
  · simp [n]
  rw [p j n]

def Stable (X : FRep k G) (s : G) : Prop :=
  ∀ m : ℕ, 0 < m → Set.InjOn (· ^ m) (values X s)

theorem pow_vec {v : X} {x : k} (h : X.ρ s v = x • v) (m : ℕ) :
    X.ρ (s^m) v = x ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_mul, End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']

theorem of_pow_vec (hs : Split X (fun _ : Unit => s)) (st : Stable X s)
    {v : X} {x : k} (hx : x ∈ values X s) {m : ℕ} (hm : 0 < m)
    (h : X.ρ (s ^ m) v = x ^ m • v) : X.ρ s v = x • v := by
  obtain ⟨J,b,w,d,_⟩ := hs
  have e : Diag X (fun _ : Unit => s ^ m) b (w ^ m) :=
    fun j i => pow_vec (d j i) _
  exact d.eig () (fun j n => st m hm (mem_of_weight (d.mem j) ()) hx (e.ident n (i := ()) h))

theorem aligned_of_full (hs : Split X (fun _ : Unit => s)) (st : Stable X s)
    (sp : Split X T.subtype) {m : ℕ} (hm : 0 < m) (mem : s ^ m ∈ T)
    (full : Nat.card (weights X T.subtype) ≤ Nat.card (values X s)) :
    Aligned X s T := by
  let o : T := ⟨_,mem⟩
  have : Finite (weights X T.subtype) := sp.finite
  have val (x : values X s) :
      ∃ u : weights X T.subtype, u.val o = x.val ^ m := by
    obtain ⟨v,n,e⟩ := mem_values.mp x.property
    have z : x.val ^ m ∈ values X (T.subtype o) := mem_values.mpr ⟨v,n,pow_vec e m⟩
    rw [sp.values_eq] at z
    obtain ⟨u,p,q⟩ := z
    exact ⟨⟨u,p⟩, q⟩
  choose f hf using val
  have inj {x y} (e : (f x).val o = (f y).val o) : x = y :=
    Subtype.ext (st m hm x.property y.property ((hf x).symm.trans (e.trans (hf y))))
  have fi : Function.Injective f := fun _ _ e => inj (by rw [e])
  have bij := fi.bijective_of_nat_card_le full
  refine ⟨Equiv.ofBijective f bij, fun x v => ?_⟩
  change _ ↔ ∀ t, _ = (f x).val t • v
  refine ⟨?_,fun h => of_pow_vec hs st x.property hm (by rw [← hf]; exact h o)⟩
  intro h t
  obtain ⟨J,b,w,d,_⟩ := sp
  apply d.eig
  intro j n
  obtain ⟨y,ey⟩ := bij.2 ⟨_,d.mem j⟩
  have eq : w j o = (f x).val o := by rw [hf]; exact d.ident n (i := o) (pow_vec h m)
  obtain rfl : y = x := inj (by rw [ey]; exact eq)
  rw [ey]
