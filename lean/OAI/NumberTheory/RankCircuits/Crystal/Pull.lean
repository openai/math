module
public import OAI.NumberTheory.RankCircuits.Crystal.Hull
public import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

variable {p : Fog} {X Y Z D E F : Type*}
variable [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
variable [AddCommMonoid E] [Preorder E] [CanonicallyOrderedAdd E] [IsOrderedAddMonoid E]
variable [AddCommMonoid F] [Preorder F] [CanonicallyOrderedAdd F] [IsOrderedAddMonoid F]

theorem Hull.pack_pull {M} {f : X → ℂ} (hf : Hull p M f) (k : Y → X)
    {S : Series p Y D} {d b} (h₀ : S.Pack d b 1)
    (step : ∀ {a}, M a → S.Pack d b (a ∘ k)) : S.Pack d b (f ∘ k) := by
  induction hf with
  | zero => change S.Pack _ _ 0; simpa using h₀.smul (p.b0 _)
  | basic h => exact step h
  | add _ _ j k => exact j.add k
  | smul _ h j => exact j.smul h

namespace Series

/-- Pull back all arrays of degree d in S using one denominator in T. -/
def Pull (S : Series p X D) (d : D) (k : Y → X) (T : Series p Y E) (e : E) :=
  ∃ b, ∀ {f}, S.At d f → T.Pack e b (f ∘ k)

variable {S : Series p X D} {T : Series p Y E} {U : Series p Z F}
  {d d' : D} {e e' : E} {k : Y → X} {f : X → ℂ}

theorem pull (h : ∀ {f}, S.At d f → T.At e (f ∘ k)) : S.Pull d k T e :=
  ⟨1,fun hf => ⟨fun _ => p.t1,at_one,by simpa using h hf⟩⟩

theorem Pull.inflate (h : S.Pull d k T e) (he : e ≤ e') : S.Pull d k T e' :=
  let ⟨_,h⟩ := h; ⟨_,fun hf => (h hf).inflate he⟩
theorem Pull.restrict (h : S.Pull d k T e) (hd : d' ≤ d) : S.Pull d' k T e :=
  let ⟨_,h⟩ := h; ⟨_,fun hf => h (hf.inflate hd)⟩

theorem Pack.pull {a b} (h : S.Pack d a f)
    (g : ∀ {f}, S.At d f → T.Pack e b (f ∘ k)) :
    T.Pack e (b*(a ∘ k)) (f ∘ k) :=
  have r := g h.2.1
  ⟨fun y => (r.1 y).mul₀ (h.1 (k y)), r.2.2, by rw [mul_assoc]; exact (g h.2.2).2.2⟩

theorem Pull.trans {l i} (h : S.Pull d k T e) (h' : T.Pull e l U i) :
    S.Pull d (k ∘ l) U i :=
  let ⟨_,h⟩ := h; let ⟨_,h'⟩ := h'
  ⟨_,fun hf => (h hf).pull h'⟩

theorem Fr.pull (hf : S.Fr d f) (h : S.Pull d k T e) : T.Fr e (f ∘ k) :=
  let ⟨_,hf⟩ := hf; let ⟨_,h⟩ := h
  (Pack.pull hf h).solo

variable {n : ℕ}

theorem Pack.near {b g} (hf : (S.soft n).Pack d b f) (h : ∀ x, p.Same n (g x) (f x)) :
    (S.soft n).Pack d b g :=
  ⟨hf.1,hf.2.1,hf.2.2.near (fun x => (hf.2.1.valid x).same (h x))⟩

theorem Pack.soft {b} (hf : S.Pack d b f) : (S.soft n).Pack d b f :=
  ⟨hf.1,hf.2.1.soft,hf.2.2.soft⟩

theorem Pull.soft_in (h : S.Pull d k (T.soft n) e) :
    (S.soft n).Pull d k (T.soft n) e := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,fun hf => ?_⟩
  obtain ⟨_,hf,v⟩ := hf
  exact (h hf).near (fun _ => v _)

theorem Pull.soft_out (h : S.Pull d k T e) : S.Pull d k (T.soft n) e :=
  let ⟨_,h⟩ := h; ⟨_,fun hf => (h hf).soft⟩

theorem Pull.soft (h : S.Pull d k T e) : (S.soft n).Pull d k (T.soft n) e :=
  h.soft_out.soft_in

def tensor (S : Series p X D) (T : Series p Y E) : Series p (X × Y) (D × E) where
  At d := Hull p (fun u => ∃ f g, S.At d.1 f ∧ T.At d.2 g ∧
    u = fun t => f t.1 * g t.2)
  valid := by
    intro d u h t
    refine h.bound ?_
    rintro _ ⟨_,_,f,g,rfl⟩
    exact (f.valid _).lmul (g.valid _)
  inflate := by
    intro d e u h he
    exact h.mono fun ⟨_,_,f,g,q⟩ => ⟨_,_,f.inflate he.1,g.inflate he.2,q⟩
  addAt := Hull.add
  mulAt := by
    intro d e u v hu hv
    refine hu.mul hv ?_
    rintro _ _ ⟨_,_,f,g,rfl⟩ ⟨_,_,a,b,rfl⟩
    exact .basic ⟨_,_,f.mul a,g.mul b,funext fun _ => mul_mul_mul_comm ..⟩
  constAt := fun ha => .basic ⟨_,_,at_c ha,at_one,funext fun _ => (mul_one _).symm⟩

theorem At.tensor {g} (hf : S.At d f) (hg : T.At e g) :
    (S.tensor T).At (d,e) (fun t => f t.1 * g t.2) :=
  Hull.basic ⟨_,_,hf,hg,rfl⟩

theorem At.fst (hf : S.At d f) : (S.tensor T).At (d,e) (f ∘ Prod.fst) :=
  Hull.basic ⟨_,_,hf,at_one,funext fun _ => (mul_one _).symm⟩
theorem At.snd {g} (hg : T.At e g) : (S.tensor T).At (d,e) (g ∘ Prod.snd) :=
  Hull.basic ⟨_,_,at_one,hg,funext fun _ => (one_mul _).symm⟩

theorem pull_fst : S.Pull d Prod.fst (S.tensor T) (d,e) := pull At.fst
theorem pull_snd : T.Pull e Prod.snd (S.tensor T) (d,e) := pull At.snd

theorem Pull.tensor {x y i j} (h : S.Pull d x U i) (h' : T.Pull e y U j) :
    (S.tensor T).Pull (d,e) (fun t => (x t,y t)) U (i+j) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := h'
  refine ⟨a*b,fun hf => Hull.pack_pull hf _ ((h at_one).mul (g at_one)).one ?_⟩
  rintro _ ⟨_,_,f,t,rfl⟩
  exact (h f).mul (g t)

/-- If rows and columns of a finite matrix belong to given series,
one saturated, it belongs to the tensor series. -/
theorem tensor_of_row_column [Finite X] [Finite Y] {m : X × Y → ℂ}
    (sat : ∀ {f} {a : ℂ}, S.At d f → (∀ x, p.B 0 (a*f x)) → S.At d (a • f))
    (row : ∀ x, T.At e (fun y => m (x,y)))
    (col : ∀ y, S.At d (fun x => m (x,y))) :
    (S.tensor T).At (d,e) m := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  suffices ∀ z : Finset X, (∀ x ∉ z, ∀ y, m (x,y)=0) → (S.tensor T).At (d,e) m from
    this Finset.univ (by simp)
  intro z
  induction z using Finset.strongInductionOn generalizing m with
  | _ z ih =>
    intro van
    by_cases h : m = 0
    · rw [h]; exact at_zero
    obtain ⟨j,hj⟩ : ∃ t, m t ≠ 0 := by
      by_contra! k; exact h (funext k)
    obtain ⟨⟨a,b⟩,_,mx⟩ := Finset.exists_max_image Finset.univ
      (fun i => p.v (m i)) ⟨j,Finset.mem_univ _⟩
    have pos := lt_of_lt_of_le (p.v.pos hj) (mx _ (Finset.mem_univ _))
    have nz : m (a,b) ≠ 0 := fun e => pos.ne (by rw [e,map_zero])
    have az : a ∈ z := by by_contra h; exact nz (van a h _)
    let f : X → ℂ := (m (a,b))⁻¹ • fun x => m (x,b)
    let g := fun y => m (a,y)
    have hg : T.At e g := row a
    have hf : S.At d f := sat (col b) fun x => by
      rw [p.ble,map_mul,map_inv₀]
      exact (inv_mul_le_one₀ pos).mpr (mx _ (Finset.mem_univ _))
    let c := fun t : X × Y => f t.1 * g t.2
    rw [← sub_add_cancel m c]
    refine At.add (ih (z.erase a) (Finset.erase_ssubset az) ?_ ?_ ?_) (hf.tensor hg)
    · intro x; exact (row x).sub (hg.smul (hf.valid x))
    · intro y
      rw [show (fun x => (m-c) (x,y)) = (fun x => m (x,y)) - g y • f
        from funext fun x => congrArg (m (x,y)-·) (mul_comm (f x) _)]
      exact (col y).sub (hf.smul (hg.valid y))
    · intro x hx y
      simp only [Finset.mem_erase, not_and_or, not_not] at hx
      rcases hx with h|h
      · simp [c,f,g,h,nz]
      · simp [c,f,van x h]

def adjoin (S : Series p X D) (u : X → ℂ) (bound : ∀ x, p.B 0 (u x)) :
    Series p X D where
  At d := Hull p (fun g => ∃ f, ∃ i : ℕ, S.At d f ∧ g = f*u^i)
  valid := by
    intro d g h x
    refine h.bound ?_
    rintro _ ⟨_,i,f,rfl⟩
    exact (f.valid x).lmul ((bound _).pow₀ _)
  inflate := fun h le => h.mono fun ⟨_,_,f,q⟩ => ⟨_,_,f.inflate le,q⟩
  addAt := Hull.add
  mulAt := by
    intro d e _ _ hu hv
    refine hu.mul hv ?_
    rintro _ _ ⟨_,i,f,rfl⟩ ⟨_,j,g,rfl⟩
    exact .basic ⟨_,i+j,f.mul g,by rw [pow_add]; exact mul_mul_mul_comm ..⟩
  constAt := fun ha => .basic ⟨_,0,at_c ha,by simp⟩

variable {u : X → ℂ} {bound : ∀ x, p.B 0 (u x)}

theorem At.adjoin (hf : S.At d f) : (S.adjoin u bound).At d f :=
  Hull.basic ⟨_,0,hf,by simp⟩
theorem pull_adjoin : S.Pull d id (S.adjoin u bound) d :=
  pull fun h => h.adjoin
theorem adjoin_self : (S.adjoin u bound).At d u :=
  Hull.basic ⟨_,1,at_one,by simp⟩

theorem Pull.adjoin (h : S.Pull d k (T.soft n) e)
    (low : ∀ x, p.B 1 (u x))
    (hu : (T.soft n).Fr e' (u ∘ k)) :
    (S.adjoin u bound).Pull d k (T.soft n) (e + n • e') := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,v⟩ := hu
  have all (i : ℕ) : (T.soft n).Pack (n • e') (b^n) ((u ∘ k)^i) := by
    rcases le_total i n with hi|hi
    · exact Pack.pow_of_le v hi
    have z := Pack.pow v n
    exact ⟨z.1,z.2.1,at_tiny fun x => (z.2.1.valid x).lmul
      (((low (k x)).pow i).mono (by omega))⟩
  refine ⟨_,fun hf => Hull.pack_pull hf _ ((h at_one).mul (all 0)).one ?_⟩
  rintro _ ⟨_,i,f,rfl⟩
  exact (h f).mul (all i)

end Series
end OAI.NumberTheory.RankCircuits.Crystal
