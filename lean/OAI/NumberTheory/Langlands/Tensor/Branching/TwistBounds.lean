module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Twist
public import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# Elementary bounds and subadditivity for a permutation list
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Finset Price

variable {ι X Y K α β γ : Type} [Field K] {q : Price Y K} {τ : Tariff K}

private theorem send [Finite α] [Fintype ι] (hq : q.Law τ) (c : Y)
    (A : Format Y α) (t : α → K)
    {D : ι → Type} [fin: ∀ i, Finite (D i)] (f : ι → Y) (g : α → ∀ i, D i)
    (h : A.Encodes (.legs f) g) :
    q.eval A t ≤ τ.vec t + ↑(∑ i, q.gap τ c (f i) * Real.log (Nat.card (D i))) := by
  have hp := Pads.pad t g h
  have one : (Format.legs (α:=D) fun _ => c) = .single c := by
    ext y u v
    simp only [Format.legs_eqAt,Format.single_eqAt]
    exact ⟨fun k e => funext (fun i => k i e.symm),fun k i e => congrFun (k e.symm) i⟩
  rw [τ.vec_pad g hp.injective hp.coeff hp.zero,eval, Test.pad g hp]
  change q.eval _ _ ≤ _
  simpa only [one,hq.single] using hq.legs_move (fun _ => c) f (pad g t)

/-- Cost of sending one special leg together with an indexed family of legs. -/
public theorem send_more [Finite α] [Finite β] [Fintype ι] (hq : q.Law τ) (c : Y)
    (A : Format Y α) (t : α → K)
    {D : ι → Type} [∀ i, Finite (D i)]
    (o : Y) (b : α → β) (f : ι → Y) (g : α → ∀ i, D i)
    (h : ∀ y j k, A.eqAt y j k ↔
      (o = y → b j = b k) ∧ ∀ i, f i = y → g j i = g k i) :
    q.eval A t ≤ τ.vec t + ↑(q.gap τ c o * Real.log (Nat.card β) +
      ∑ i, q.gap τ c (f i) * Real.log (Nat.card (D i))) := by
  let D' : Option ι → Type := Option.rec β D
  let fin : ∀ i, Finite (D' i) := fun
    | none => ‹Finite β›
    | some i => inferInstanceAs (Finite (D i))
  have k := send (ι:=Option ι) hq c A t (D:=D') (fin:=fin) (Option.rec o f)
    (fun j => Option.rec (b j) (g j)) (by
      intro y j k
      rw [Format.legs_eqAt,h,Option.forall])
  rw [Fintype.sum_option] at k
  exact k

namespace Deck

variable (d : Deck ι) (f : Fold ι X Y) [Finite α]

public theorem entries_vec (τ : Tariff K) (t : α → K) :
    τ.vec (d.entries t) =
    ↑(τ.side * Real.log (Fintype.card d.Letter)) + Fintype.card d.P • τ.vec t := by
  have e : d.entries t = outer (fun _ => 1) (tpi fun _ => t) := by
    ext; simp [entries,outer,tpi,finprod_eq_prod_of_fintype]
  rw [e,τ.vec_outer,τ.vec_pi,sum_const,card_univ,τ.vec_eq,
    soft_const τ.side_nonneg,τ.charge_one,zero_add,Nat.card_eq_fintype_card]

public theorem twist_bound (hq : q.Law τ) (hna : τ.side = 0)
    (c : Y) (A : Format X α) (t : α → K) :
    q (d.twist f (Test.mk A t)) ≤ Fintype.card d.P • τ.vec t +
    ↑(q.gap τ c f.origin * Real.log (Fintype.card d.Letter) +
      ∑ p, ∑ x ∈ A.support, q.gap τ c (d.site f p x) * Real.log (Nat.card (A.Key x))) := by
  have k := send_more hq c (d.twistFormat f A) (d.entries t)
    (D:=fun px : d.P × A.support => A.Key px.2)
    f.origin Prod.fst (fun px => d.site f px.1 px.2)
    (fun i px => A.key px.2 (i.2 (d.pre i.1 (f.page px.2) px.1))) (by
      intro y j k
      rw [twist_eqAt]
      simp only [Format.key_eq]
      apply and_congr_right
      intro _
      constructor
      · exact fun h px => h px.1 px.2
      · intro h p x e
        by_cases hx : x ∈ A.support
        · exact h (p,⟨x,hx⟩) e
        exact A.on_support hx ..)
  rw [entries_vec,hna,zero_mul,WithBot.coe_zero,zero_add,Nat.card_eq_fintype_card,
    Fintype.sum_prod_type] at k
  rw [twist_mk]
  change q.eval _ _ ≤ _
  simp_rw [←sum_attach A.support]
  exact k

public theorem twist_matrix [Finite β] [Finite γ] (hq : q.MatrixLaw τ)
    (x : X) (M : Matrix β α K) (C : Format X γ) (t : α × γ → K) :
    q (d.twist f (Test.mk ((Format.single x).prod C) (act M t))) ≤
      q (d.twist f (Test.mk ((Format.single x).prod C) t)) +
      Fintype.card d.P • τ.op M := by
  classical
  let := Fintype.ofFinite α
  have e : d.splitEntries (f.page x) (act M t) =
      act (piM (fun _ => M)) (d.splitEntries (f.page x) t) := by
    ext
    simp [splitEntries,act,finsum_eq_sum_of_fintype,Fintype.prod_sum,
      finprod_eq_prod_of_fintype,prod_mul_distrib]
  have ha {δ : Type} (z) (hz : f.page z ≠ f.page x) (i j : δ) :
      (Format.single x).eqAt z i j := by
    simp [show z ≠ x from mt (congrArg f.page) hz]
  rw [twist_split _ _ ha,twist_split _ _ ha,e]
  simp_rw [Format.map_single]
  have k := CostLE.pi (fun p => hq.matrix (d.site f p x) M)
    (d.twistFormat f C) (d.splitEntries (f.page x) t)
  rw [sum_const,card_univ] at k
  exact k

public theorem twist_subadd (hq : q.WeakLaw τ) (s t : Test X K) :
    q (d.twist f (s*t)) ≤ q (d.twist f s) + q (d.twist f t) := by
  induction s using Test.ind with | @h α _ A s =>
  induction t using Test.ind with | @h β _ B t =>
  rw [Test.mk_mul,twist_mk,twist_mk,twist_mk,←hq.mul,Test.mk_mul]
  let i : d.Row (α × β) ↪ d.Row α × d.Row β :=
    ⟨fun a => ((a.1, fun p => (a.2 p).1),(a.1, fun p => (a.2 p).2)),
      Function.LeftInverse.injective (g:=fun z => (z.1.1, fun p => (z.1.2 p,z.2.2 p)))
        (fun _ => rfl)⟩
  have fmt : d.twistFormat f (A.prod B) =
      ((d.twistFormat f A).prod (d.twistFormat f B)).pull i := by
    ext
    simp [twist_eqAt,i,forall_and, and_assoc,and_left_comm]
  have en : d.entries (outer s t) = outer (d.entries s) (d.entries t) ∘ i := by
    ext; simp [entries,i,outer,prod_mul_distrib]
  rw [fmt,en]
  apply hq.box_pull
  rintro ⟨⟨l,a⟩,m,b⟩ h
  obtain ⟨_,⟨z,rfl⟩,h₁,h₂⟩ := h f.origin
  obtain rfl : l = m := (h₁.1 rfl).trans (h₂.1 rfl).symm
  exact ⟨(l,fun p => (a p,b p)), rfl⟩


open Classical

@[expose] public def folded (s : Finset X) [Fintype ι] : Finset Y :=
  insert f.origin (univ.biUnion fun i => s.image (f.atSite i))

omit [Finite α] in
public theorem on_twist [Fintype ι] {s : Finset X} {A : Format X α} (h : A.On s) :
    (d.twistFormat f A).On (folded f s) := by
  intro y hy i j
  rw [folded,mem_insert] at hy
  refine ⟨fun e => (hy (Or.inl e.symm)).elim,fun p x e => h ?_ _ _⟩
  exact fun hx => hy (Or.inr (mem_biUnion.mpr ⟨_,mem_univ _,mem_image.mpr ⟨x,hx,e⟩⟩))

public theorem twist_relabel (r : X → X) (R : Y → Y)
    (hp : ∀ x, f.page (r x) = f.page x)
    (hs : ∀ i x, f.atSite i (r x) = R (f.atSite i x))
    (ho : R f.origin = f.origin) (z : Test X K) :
    d.twist f (Test.relabel r z) = Test.relabel R (d.twist f z) := by
  induction z using Test.ind with | _ A t =>
  rw [Test.relabel_mk,twist_mk,twist_mk,Test.relabel_mk]
  congr 1
  ext y a b
  simp only [twist_eqAt,Format.map_eqAt,site]
  constructor
  · rintro ⟨l,h⟩ w rfl
    refine ⟨fun e => l (e ▸ ho.symm),?_⟩
    rintro p x rfl
    simpa only [hp] using h p (r x) (hs _ _) x rfl
  · intro h
    refine ⟨fun e => (h f.origin (ho.trans e)).1 rfl,?_⟩
    rintro p _ e x rfl
    rw [hp]
    exact (h _ ((hs _ _).symm.trans e)).2 _ _ rfl

end Deck
end OAI.NumberTheory.Langlands.Tensor.Branching
