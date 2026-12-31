module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Color
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Codec

/-!
# Erasing a triangle permutation

Add the panel temperature ramp. Both it and its sum with a
mode-dependent stencil are sums of prefix temperatures. Hence
adding to a triangle-permuted stencil erases the permutation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Panel

variable (P : Panel)

abbrev Index (J : Type) := Fin P.n × J

variable {A : Alphabet} {S : Static} {C : Climate S} {J : Type}

def flat (e : A ≃ P.cells J) : A ≃ (P.Index J → P.digit) :=
  e.trans (Equiv.curry _ _ _).symm

def ramp (t : ℝ) : P.Index J → ℝ :=
  ∑ k : Fin P.n, tint (fun i => i.1 < k) t

def stencil (s : Side) (j : J) (t : ℝ) : P.Index J → ℝ :=
  tint (fun i => needed s j i.2) t

private lemma shift (s : Side) (j : J) (t : ℝ) :
    P.stencil s j t + P.ramp t =
      ∑ k : Fin P.n, tint (fun i => i.1 < k ∨ (i.1 = k ∧ needed s j i.2)) t := by
  classical
  funext i
  simp only [Pi.add_apply, ramp, stencil, Finset.sum_apply,tint_apply]
  rw [← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single i.1]
  · simp
  · intro b _ he; simp [Ne.symm he]
  · simp

variable [Fintype J]

abbrev Axis (s : Side) (j : J) : Alphabet :=
  Lab.ofFinite (P.cells {i // needed s j i})

open Classical in
def axis (e : A ≃ P.cells J) (s : Side) (j : J) : Port (P.Axis s j) A where
  get x := P.project s j (e x)
  put x a := e.symm (fun k i => if h : needed s j i then a k ⟨i,h⟩ else e x k i)
  get_put x a := by funext k i; simp [project,i.property]
  put_get x := by simp [project]
  put_put x a b := by congr; funext k i; by_cases h : needed s j i <;> simp [h]

variable (e : A ≃ P.cells J)

abbrev grid (C : Climate S) := color C (P.flat e)

lemma grid_law (h : C.Valid) : ColorLaw C (P.flat e) (P.grid e C) :=
  color_law h _

lemma grid_stencil (h : C.Valid) (s : Side) (j : J) {t : ℝ} (ht : 0 ≤ t) :
    P.grid e C (P.stencil s j t) = C.tag (P.axis e s j) t := by
  obtain ⟨X,r,eq,u⟩ := (P.grid_law e h).shade (fun i => needed s j i.2)
  rw [stencil,u]
  refine h.tag_eq_hot ht (fun a b => (eq a b).trans ?_)
  exact ⟨fun k => funext fun n => funext fun i => k (n,i) i.property,
    fun k i hi => congrFun (congrFun k i.1) ⟨i.2,hi⟩⟩

theorem erase (h : C.Valid) (s : Side) (j : J)
    {g : Equiv.Perm (P.cells J)} (hg : P.Triangle g) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (P.axis (e.trans g) s j) t + P.grid e C (P.ramp t) =
      P.grid e C (P.stencil s j t) + P.grid e C (P.ramp t) := by
  let r : A.Gate A := ⟨((e.trans g).trans e.symm).symm,trivial⟩
  have f (x : A) : e (r.port.get x) = g (e x) := e.apply_symm_apply _
  have k := P.grid_law e h
  have pref (p : P.Index J → Prop)
      (hp : ∀ n i, p (n,i) → ∀ l, l < n → ∀ j, p (l,j)) :
      S.run r.port (P.grid e C (tint p t)) = P.grid e C (tint p t) := by
    refine k.tint_fixed h (fun a b => ?_) ht
    change (∀ i, p i → e (r.port.get a) i.1 i.2 = e (r.port.get b) i.1 i.2) ↔
      (∀ i, p i → e a i.1 i.2 = e b i.1 i.2)
    rw [f,f,Prod.forall,Prod.forall]
    exact hg (fun n i => p (n,i)) hp _ _
  have moved : C.tag (P.axis (e.trans g) s j) t = S.run r.port (P.grid e C (P.stencil s j t)) := by
    rw [P.grid_stencil e h _ _ ht, ← Climate.tag_trans]
    refine h.tag_eq_hot ht (fun a b => ?_)
    change _ ↔ P.project s j (e (r.port.get a)) = P.project s j (e (r.port.get b))
    rw [f,f]; rfl
  have still : S.run r.port (P.grid e C (P.ramp t)) = P.grid e C (P.ramp t) :=
    k.sum_fixed h (fun m => pref _ (fun _ _ mn _ lt _ => lt.trans mn)) _
  rw [moved]
  nth_rw 1 [← still]
  rw [← Rack.run_add, ← k.add, P.shift]
  refine k.sum_fixed h (fun m => pref _ ?_) _
  intro n i hi l lt j
  exact .inl (lt.trans_le (show n ≤ m from hi.elim le_of_lt (fun g => g.1.le)))

theorem stencil_sum (s : Side) (t : ℝ) (i : P.Index J) :
    (∑ j, P.stencil s j t i) = match s with
      | .low => (Nat.card J - 1 : ℝ) * t
      | .high => t := by
  classical
  cases s with
  | high => simp [stencil,tint_apply,needed]
  | low =>
    have f (j : J) : P.stencil .low j t i = t - if i.2 = j then t else 0 := by
      by_cases h : i.2 = j <;> simp [stencil,tint_apply,needed,h]
    simp [f,Finset.sum_sub_distrib,Nat.card_eq_fintype_card,sub_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Panel
