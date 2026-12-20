module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Annex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Pane
variable {P} (D : P.Pane) {ι : Type}

lemma socle (Y : Submodule P.R P.R)
    (hp : ∀ y ∈ Y, (p.val : P.R) * y ∈ D.ideal)
    (hu : ∀ y ∈ Y, P.u * y ∈ D.ideal) : rix D.ideal Y ≤ P.q := by
  let p' := (p.val : P.R)
  let t := p'^(D.k-1) * P.u^(D.d-1)
  have pt : p'*t ∈ D.ideal :=
    box_of_dvd _ (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (show D.k ≤ D.k-1+1 by omega)) _ |>.trans (by
        rw [pow_succ', mul_assoc]))
  have ut : P.u*t ∈ D.ideal := by
    rw [show P.u*t = p'^(D.k-1) * P.u^(D.d-1+1) by dsimp [t]; ring]
    exact box_of_dvd_right _ (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  obtain ⟨ne,le⟩ := rix_annex_le pt ut
  refine (rix_le ne le_rfl ?_).trans le
  intro y hy
  by_cases k : D.k = 0
  · exact Submodule.mem_sup_left (box_of_dvd _ (by simp [k]))
  by_cases d : D.d = 0
  · exact Submodule.mem_sup_left (box_of_dvd_right _ (by simp [d]))
  let a := p'^(D.k-1)
  let b := P.u^(D.d-1)
  have I : D.ideal = box (a*p') (P.u*b) := by
    dsimp [a,b]; rw [← pow_succ, ← pow_succ', Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega)]
    rfl

  have eq : P.u*b = P.u^D.d := by dsimp [b]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [eq] at I
  obtain ⟨l,m,e⟩ := mem_box.mp ((P.baseBi.pow D.d).symm.box_cancel (a := a) |>.mp
    (show p' * y ∈ _ from by rw [box_comm, mul_comm p' a, ← I]; exact hp y hy))
  have L : P.u^D.d*l ∈ D.ideal := box_of_dvd_right _ (dvd_mul_right ..)
  have M : a*(P.u*m) ∈ D.ideal := by
    have h := sub_mem (hu y hy) (D.ideal.mul_mem_left P.u L)
    rwa [e,mul_add, add_sub_cancel_left, mul_left_comm] at h
  rw [I, box_comm, (P.baseBi.powers (D.k-1) D.d).symm.box_cancel, box_comm, ← eq,
    P.baseBi.box_cancel] at M
  obtain ⟨r,s,rfl⟩ := mem_box.mp M
  rw [e, mul_add, ← mul_assoc a, ← mul_assoc a]
  refine add_mem (Submodule.mem_sup_left L)
    (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
  · rw [I]; exact box_of_dvd _ (dvd_mul_right ..)
  · rw [mul_comm]
    exact Submodule.mem_span_singleton.mpr ⟨s,rfl⟩


variable [Fintype ι] {X Y : Subspace P ι}

def dual (X : Subspace P ι) : Subspace P ι where
  carrier := {r | ∀ x ∈ X, r ⬝ᵥ x ∈ D.ideal}
  zero_mem' _ _ := by rw [zero_dotProduct]; exact zero_mem _
  add_mem' h k _ m := by rw [add_dotProduct]; exact add_mem (h _ m) (k _ m)
  smul_mem' s _ h _ m := by rw [smul_dotProduct]; exact D.ideal.smul_mem _ (h _ m)

lemma in_dual {r} : r ∈ D.dual X ↔ ∀ x ∈ X, r ⬝ᵥ x ∈ D.ideal := Iff.rfl

lemma dual_anti (h : X ≤ Y) : D.dual Y ≤ D.dual X :=
  fun _ k _ m => k _ (h m)

lemma dual_flip : X ≤ D.dual Y ↔ Y ≤ D.dual X :=
  ⟨fun h _ y _ x => by rw [dotProduct_comm]; exact h x _ y,
   fun h _ y _ x => by rw [dotProduct_comm]; exact h x _ y⟩

lemma floor_dual (X : Subspace P ι) : D.floor ι ≤ D.dual X :=
  fun _ h _ _ => sum_mem fun _ _ => D.ideal.mul_mem_right _ (mem_lanes.mp h _)

lemma dual_floor : D.dual (D.floor ι) = ⊤ :=
  top_unique (D.dual_flip.mpr (D.floor_dual _))

lemma dual_top : D.dual (⊤ : Subspace P ι) = D.floor ι := by
  classical

  refine le_antisymm (fun r h => mem_lanes.mpr fun i => ?_) (D.floor_dual _)
  simpa using h (Pi.single i 1) Submodule.mem_top

lemma dual_step {x} (h : Step X x) : rix (D.dual (annex X x)) (D.dual X) ≤ P.q := by
  let f : (ι → P.R) →ₗ[P.R] P.R := dotProductBilin P.R P.R x
  have e (s : ι → P.R) : f s = s ⬝ᵥ x := dotProduct_comm ..
  have kill (c : P.R) (k : c • x ∈ X) : ∀ y ∈ (D.dual X).map f, c*y ∈ D.ideal := by
    rintro _ ⟨s,hs,rfl⟩
    rw [e, ← smul_eq_mul, ← dotProduct_smul]
    exact hs _ k
  suffices rix (D.dual (annex X x)) (D.dual X) = rix D.ideal ((D.dual X).map f) from
    this.le.trans (D.socle _ (kill _ h.p) (kill _ h.u))
  rw [← rix_comap]
  apply rix_congr
  intro s hs
  rw [Submodule.mem_comap, e]
  constructor
  · exact fun k => k _ (annex_le.mp le_rfl).2
  · intro k y hy
    rcases Submodule.mem_sup.mp hy with ⟨a,ha,b,hb,rfl⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨c,rfl⟩
    rw [dotProduct_add, dotProduct_smul]
    exact add_mem (hs _ ha) (D.ideal.smul_mem _ k)


lemma dual_le (h : D.floor ι ≤ X) (k : X ≤ Y) :
    rix (D.dual Y) (D.dual X) ≤ rix X Y := by
  refine D.induct (fun A B => rix (D.dual B) (D.dual A) ≤ rix A B)
    (fun _ _ => by simp [rix_of_le]) ?_ h k
  intro A x B h s b ih
  have a : A ≤ annex A x := le_sup_left
  rw [← rix_mul a b, s.rix_annex, mul_comm,
    ← rix_mul (D.dual_anti b) (D.dual_anti a)]
  exact Nat.mul_le_mul ih (D.dual_step s)

private lemma equal_piece {a b x y n : ℕ} (h : x ≤ a) (k : y ≤ b)
    (ne : y ≠ 0) (e : a*b = n) (f : y*x = n) : x = a := by
  by_contra z
  have : x*y < a*b := (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne h z)
    (Nat.pos_of_ne_zero ne)).trans_le (Nat.mul_le_mul_left _ k)
  rw [e,mul_comm,f] at this
  exact lt_irrefl _ this

lemma rix_dual_top (h : D.floor ι ≤ X) : rix (D.dual X) ⊤ = rix (D.floor ι) X := by
  have a := D.dual_le le_rfl h
  have b := D.dual_le h le_top
  rw [D.dual_floor] at a
  rw [D.dual_top] at b
  exact equal_piece a b (D.finite le_rfl _) (rix_mul h le_top)
    (rix_mul (D.floor_dual X) le_top)

lemma rix_dual (h : D.floor ι ≤ X) (k : X ≤ Y) :
    rix (D.dual Y) (D.dual X) = rix X Y := by
  apply mul_right_cancel₀ (D.finite (D.floor_dual X) ⊤)
  rw [rix_mul (D.dual_anti k) le_top, D.rix_dual_top (h.trans k), D.rix_dual_top h,
    mul_comm, rix_mul h k]


lemma dual_dual (h : D.floor ι ≤ X) : D.dual (D.dual X) = X := by
  have a : X ≤ D.dual (D.dual X) := D.dual_flip.mpr le_rfl
  refine le_antisymm (rix_one.mp (mul_right_cancel₀ (D.finite (h.trans a) ⊤) ?_)) a
  rw [one_mul, rix_mul a le_top, D.rix_dual_top (D.floor_dual _), ← D.rix_dual h le_top,
    D.dual_top]

lemma len_dual (h : D.floor ι ≤ X) (k : X ≤ Y) :
    P.len (D.dual Y) (D.dual X) = P.len X Y := by rw [len,len,D.rix_dual h k]

end Pane
end OAI.NumberTheory.RankCircuits.WPrism
