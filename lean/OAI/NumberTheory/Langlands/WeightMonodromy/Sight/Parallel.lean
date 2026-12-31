module

public import OAI.NumberTheory.Langlands.PosReal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick
public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.NumberTheory.Langlands.EN.GeoUL.RepAt.Fixed
public import OAI.NumberTheory.Langlands.KitFun.Powers
public import OAI.NumberTheory.Langlands.KitFun.FromFinite
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Parallel passive lift: replication

Same raw geometries, two limits: Thick (N,N) and passive
(T = N √ρ/k, R = 1/ρ). At metric scale k of Thick, the canonical map from the
second to the first given by repeated tensors is an isometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight
open EN Lab Filter
open scoped Topology

section
variable {G : Geo finiteKit} {A B : Lab finiteKit}

/-- `j!` copies on finite labels. -/
abbrev copies (j : ℕ) := KitFun.power (Fin j.factorial)

def copies_parts (j : ℕ) (A : Lab finiteKit) : Parts (copies j A) (fun _ : Fin j.factorial => A) where
  get i x := x i
  isMap _ := trivial
  bij := Function.bijective_id

def repeatState (j : ℕ) (x : State G A) : State G (copies j A) :=
  tensPi (copies_parts j A) (fun _ => x)

lemma repeatState_push (j) (e : Gate A B) (x : State G A) :
    repeatState j (push e x) = push ((copies j).gate e) (repeatState j x) := by
  have h : (copies j).gate e =
      (copies_parts j A).congrGate (copies_parts j B) (fun _ => e) := by
    refine Gate.ext fun x => (copies_parts j B).eq_of_get_eq fun i => ?_
    rw [Parts.get_congrGate]
    rfl
  rw [h, repeatState, repeatState, push_tensPi]

lemma repeatState_anchor (j) (t) :
    repeatState j (anchor G A t) = anchor G (copies j A) t :=
  tensPi_anchor _ _

lemma repeatState_zero (j) : repeatState j (0 : State G A) = 0 :=
  tensPi_zero _

lemma repeatState_tens (j) (x : State G A) (y : State G B) :
    repeatState j (x ⊗ₑ y) = push ((copies j).mul A B) (repeatState j x ⊗ₑ repeatState j y) := by
  have h : (copies j).mul A B =
      ((copies_parts j A).prod (copies_parts j B)).congrGate
        (copies_parts j (A.prod B)) (fun _ => Gate.refl _) := by
    refine Gate.ext fun x => (copies_parts _ _).eq_of_get_eq fun i => ?_
    rw [Parts.get_congrGate]
    rfl
  unfold repeatState
  rw [h, ← tensPi_prod, push_tensPi]
  simp

lemma dist_repeatState (j) (x y : State G A) :
    dist (repeatState j x) (repeatState j y) = √(Thick.N j) * dist x y := by
  unfold repeatState
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).1
  rw [dist_tensPi, mul_pow, Real.sq_sqrt (Thick.N_pos j).le]
  simp [Thick.N]

end

lemma copies_ok (A : Lab finiteKit) : Thick.family.ok (fun j => copies j A) := by
  refine ⟨logCard A, Eventually.of_forall fun j => ?_⟩
  apply (div_le_iff₀ (Thick.N_pos j)).2
  change logCard (Fin j.factorial → A) ≤ _
  unfold logCard Thick.N
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, mul_comm]

def spool : KitFun finiteKit Thick.kit :=
  KitFun.fromFinite Thick.family copies copies_ok

abbrev thickDiv : ULScale ℕ := ⟨Thick.N, Thick.N, Thick.N_pos, Thick.N_pos⟩

def passiveDiv (k ρ : PosReal) : ULScale ℕ where
  R _ := ρ.val⁻¹
  T j := Thick.N j * √ρ / k
  R_pos _ := inv_pos.mpr ρ.2
  T_pos j := div_pos (mul_pos (Thick.N_pos j) (Real.sqrt_pos.mpr ρ.2)) k.2

structure Repeat (k ρ : PosReal) (G : Geo finiteKit) (H : Geo Thick.kit) where
  app {A} : State G A → State H (spool A)
  dist {A} (x y : State G A) : k.val * dist (app x) (app y) = dist x y
  zero (A) : app (0 : State G A) = 0
  anchor (A t) : app (anchor G A t) = anchor H _ (t * √ρ / k)
  push {A B} (e : Gate A B) (x : State G A) : app (push e x) = push (spool.gate e) (app x)
  tens {A B} (x : State G A) (y : State G B) :
    app (x ⊗ₑ y) = EN.push (spool.mul A B) (app x ⊗ₑ app y)


variable {Gs : ℕ → Geo finiteKit} {G : Geo finiteKit} {H : Geo Thick.kit}
  {k ρ : PosReal}
  (L : GeoUL Thick.U.fixedLens (passiveDiv k ρ) Gs G)
  (M : GeoUL Thick.family.lens thickDiv Gs H)
  {A : Lab finiteKit} {xs ys : ∀ j, State (Gs j) A} {x y : State G A}

include L in
private theorem dist_lim (hx : L.Rep xs x) (hy : L.Rep ys y) :
    Tendsto (fun j => dist (repeatState j (xs j)) (repeatState j (ys j)) / thickDiv.D j)
      Thick.U.f (𝓝 (dist x y / k)) := by
  refine ((hx.dist hy).div_const k.val).congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [dist_repeatState]
  unfold ULScale.D
  simp only [passiveDiv, Real.sqrt_inv]
  have := Thick.N_pos j
  have := k.2
  have := ρ.2
  field_simp

private theorem entry (x : State G A) :
    ∃ z : State H (spool A), ∀ xs : ∀ j, State (Gs j) A, L.Rep xs x →
      M.Rep (fun j => repeatState j (xs j)) z := by
  obtain ⟨xs, hx⟩ := L.exists_rep x
  have hd := dist_lim L hx (L.zero A)
  simp only [repeatState_zero] at hd
  obtain ⟨z, hz⟩ := M.exists_lim (spool A) ⟨_, hd.eventually (ge_mem_nhds (lt_add_one _))⟩
  refine ⟨z, fun ys hy => hz.rep_iff.mpr ?_⟩
  simpa only [dist_self, zero_div] using! dist_lim L hy hx

theorem exists_repeat :
    ∃ R : Repeat k ρ G H, ∀ A (xs : ∀ j, State (Gs j) A) (x), L.Rep xs x →
      M.Rep (fun j => repeatState j (xs j)) (R.app x) := by
  choose app happ using fun A => entry (A := A) L M
  refine ⟨⟨app _, ?_, ?_, ?_, ?_, ?_⟩, fun A xs x => happ A x xs⟩
  · intro A x y
    obtain ⟨xs, hx⟩ := L.exists_rep x
    obtain ⟨ys, hy⟩ := L.exists_rep y
    rw [tendsto_nhds_unique ((happ A x _ hx).dist (happ A y _ hy)) (dist_lim L hx hy)]
    field_simp [k.2.ne']
  · intro A
    have h := happ A 0 _ (L.zero A)
    simp only [repeatState_zero] at h
    exact h.unique (M.zero _)
  · intro A t
    let ts j := t * (passiveDiv k ρ).T j
    have h := happ _ _ _ (L.anchor A (ts := ts) (t := t) (by
      refine tendsto_const_nhds.congr fun j => ?_
      exact (mul_div_cancel_right₀ _ ((passiveDiv k ρ).T_pos j).ne').symm))
    simp only [repeatState_anchor] at h
    refine h.unique (M.anchor _ (tendsto_const_nhds.congr fun j => ?_))
    dsimp only [ts, passiveDiv, thickDiv]
    field_simp [(Thick.N_pos j).ne']
  · intro A B e x
    obtain ⟨xs, hx⟩ := L.exists_rep x
    have h := happ B _ _ (hx.push_const e)
    simp only [repeatState_push] at h
    exact h.unique ((happ A x _ hx).push _ _ (KitFun.fromFinite_gate _ _ _ e))
  · intro A B x y
    obtain ⟨xs, hx⟩ := L.exists_rep x
    obtain ⟨ys, hy⟩ := L.exists_rep y
    have h := happ (A.prod B) _ _ (hx.tens hy)
    simp only [repeatState_tens] at h
    exact h.unique (((happ A x _ hx).tens (happ B y _ hy)).push _ _
      (KitFun.fromFinite_mul _ _ _ A B))

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight

