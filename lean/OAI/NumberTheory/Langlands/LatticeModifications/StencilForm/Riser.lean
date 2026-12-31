module

public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm.Tangential

/-!
# Epicenter form is determined by one mixed slice

Use any realization, then compare others by the common stationary
slice (the projectivized directions). For vanishing and leading-term
criteria, we only need pure fee-axis and pure horizontal inputs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StencilForm

variable {m d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  (F : StencilForm d (V × ℝ))

def rise (ls : List V) (n : ℕ) :=
  F.table (ls.map (fun x => (x,0)) ++ List.replicate n (0,1))

lemma rise_lead (ls : List V) : F.rise ls m = F.lead m ls :=
  rfl

lemma expand (ls : List V) (n : ℕ) (x : V) (y : ℝ) (ks) :
    F.table (ls.map (fun x => (x,0)) ++ List.replicate n (0,1) ++ (x,y)::ks) =
      F.table ((x::ls).map (fun x => (x,0)) ++ List.replicate n (0,1) ++ ks) +
      y * F.table (ls.map (fun x => (x,0)) ++ List.replicate (n+1) (0,1) ++ ks) := by
  rw [move, show ((x,y) : V × ℝ) = (x,0) + y • (0,1) by ext <;> simp,
    F.add,F.smul, List.replicate_succ]
  simp only [List.map_cons,List.cons_append,List.append_assoc]
  rw [move]

lemma tangential_of_rise (h : ∀ (ls : List V), m < ls.length →
    ∀ n, F.rise ls n = 0) : F.Tips m := by
  intro ls hl ks
  suffices ∀ n, F.table (ls.map (fun x => (x,0)) ++ List.replicate n (0,1) ++ ks) = 0 by
    simpa using this 0
  induction ks generalizing ls with
  | nil => simpa [rise] using h ls hl
  | cons xy ks ih =>
    intro n
    rw [expand,ih _ (by simp; omega),ih _ hl,mul_zero,add_zero]

lemma ext_rise (G : StencilForm d (V × ℝ))
    (h : ∀ ls n, F.rise ls n = G.rise ls n) : F = G := by
  suffices F.table = G.table by cases F; cases G; congr
  funext ks
  suffices ∀ (ls : List V) n,
      F.table (ls.map (fun x => (x,0)) ++ List.replicate n (0,1) ++ ks) =
      G.table (ls.map (fun x => (x,0)) ++ List.replicate n (0,1) ++ ks) from this [] 0
  induction ks with
  | nil => simpa [rise] using h
  | cons xy ks ih =>
    intro ls n
    rw [expand,expand,ih,ih]

end OAI.NumberTheory.Langlands.LatticeModifications.StencilForm
