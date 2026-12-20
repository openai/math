module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Price
public import OAI.NumberTheory.EllipticRank.Rebase.Toll

/-!
# Rectangular mask relations from single-column masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace SaleRow

variable {G : Scale} {κ : Sig G} {C : HX G κ} {X Y W Z : C.Obj}

section
open Knobs

def glue (x y w : κ.Wire) :
    κ.Arr (Knobs.prod (Knobs.prod x w) (Knobs.prod y w)) (Knobs.prod (Knobs.prod x y) w) :=
  ((fst x w).prod (fst y w)).pair
    (((snd x w).comp (fst ..)) + ((snd y w).comp (snd ..)))

private theorem act_glue {x y w : κ.Wire} {o}
    (a : C.Pin o x) (b : C.Pin o y) (c d : C.Pin o w) :
    C.act (glue x y w) ((a.pair c).pair (b.pair d)) =
      (a.pair b).pair (c + d) := by simp [glue]

end

private theorem pin_eq {o} (f : X ⟶ₕ Z) (g : W ⟶ₕ Z) (a : C.Pin o X.wire) (c : C.Pin o W.wire) :
    a.pair c ∈ₕ (f.copair g).ker.zone ↔
      ∃ h k, f (X.view a h) + g (W.view c k) = 0 := by
  constructor
  · intro m
    obtain ⟨h,k⟩ : a ∈ₕ X.num ∧ c ∈ₕ W.num := by
      simpa using Zone.mem_prod.mp ((f.copair g).ker.hi m)
    use h,k
    have : (X.view a h).pair (W.view c k) ∈ₕ (f.copair g).ker := by
      rwa [El.pair_view,Sub.view_mem]
    simpa [-El.pair_view] using this
  · rintro ⟨h,k,e⟩
    have : (X.view a h).pair (W.view c k) ∈ₕ (f.copair g).ker := by
      simpa [-El.pair_view]
    rwa [El.pair_view,Sub.view_mem] at this

private theorem pin3 {o} (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) (k : W ⟶ₕ Z)
    (a : C.Pin o X.wire) (b : C.Pin o Y.wire) (c : C.Pin o W.wire) :
    (a.pair b).pair c ∈ₕ ((f.copair g).copair k).ker.zone ↔
      ∃ a' b' c', f (X.view a a') + g (Y.view b b') + k (W.view c c') = 0 := by
  rw [pin_eq]
  constructor
  · rintro ⟨m,h,e⟩
    obtain ⟨r,s⟩ : a ∈ₕ X.num ∧ b ∈ₕ Y.num := by simpa using Zone.mem_prod.mp m
    use r,s,h
    rw [← El.pair_view _ _ r s] at e
    simpa [-El.pair_view] using e
  · rintro ⟨r,s,h,e⟩
    refine ⟨Zone.mem_prod.mpr (by simp [r,s]),h,?_⟩
    rw [← El.pair_view _ _ r s]
    simpa [-El.pair_view]

theorem glue_ker (f : X ⟶ₕ Z) (g : Y ⟶ₕ Z) (k : W ⟶ₕ Z) (surj : k.Surjective) :
    ((f.copair g).copair k).ker.zone =
      ((f.copair k).ker.zone.prod (g.copair k).ker.zone).image
        (glue X.wire Y.wire W.wire) := by
  apply le_antisymm
  · intro o x
    rw [← x.eta, ← x.fst.eta]
    generalize x.fst.fst = a
    generalize x.fst.snd = b
    generalize x.snd = c
    rw [pin3,Zone.mem_image]
    rintro ⟨r,s,t,e⟩
    obtain ⟨d,h,eq⟩ := Obj.exists_view.mp (surj (-f (X.view a r)))
    refine ⟨(a.pair d).pair (b.pair (c - d)), Zone.mem_prod.mpr ?_, ?_⟩
    · rw [Pin.fst_pair,Pin.snd_pair,pin_eq,pin_eq]
      refine ⟨⟨r,h,by rw [eq,add_neg_cancel]⟩,s, W.num.sub_mem t h, ?_⟩
      rw [← Obj.sub_view (h := t) (k := h),Hom.apply_sub,eq,sub_neg_eq_add,
        ← add_assoc,add_comm _ (f _),← add_assoc]
      exact e
    · rw [act_glue,add_comm,sub_add_cancel]
  · intro o x m
    obtain ⟨p,u,rfl⟩ := Zone.mem_image.mp m
    rw [← p.eta,← p.fst.eta,← p.snd.eta] at u ⊢
    rw [Zone.mem_prod,Pin.fst_pair,Pin.snd_pair,pin_eq,pin_eq] at u
    obtain ⟨⟨r,t,e⟩,s,h,d⟩ := u
    rw [act_glue,pin3]
    use r,s,W.num.add_mem t h
    rw [← Obj.add_view (h := t) (k := h),Hom.apply_add, add_add_add_comm,e,d,add_zero]

end SaleRow

open SaleRow

namespace Plates
variable {plain : Bool} (z : Plates plain) {n : ℕ}
variable {s : Slot} {x y : ℝˢ}

theorem MMN_zero (A : Fin 1 → z.branch) :
    z.MMN s x y A = z.MM s x y (A 0) :=
  z.row_ker ..

theorem MMN_succ (surj : (z.ev s y).Surjective) (A : Fin (n+2) → z.branch) :
    z.MMN s x y A =
      ((z.MM s x y (A 0)).prod (z.MMN s x y (fun i => A i.succ))).image
        (glue z.w (cord z.w n) z.w) := by
  rw [← z.row_ker]
  exact glue_ker (z.column s x (A 0)) (stripe (fun i => z.column s x (A i.succ))) _ surj

theorem MMN_congr {t : Slot} {x' y' : ℝˢ}
    (surj : (z.ev s y).Surjective) (surj' : (z.ev t y').Surjective)
    (A : Fin (n+1) → z.branch)
    (h : ∀ i, z.MM s x y (A i) = z.MM t x' y' (A i)) :
    z.MMN s x y A = z.MMN t x' y' A := by
  induction n with
  | zero =>
    exact (z.MMN_zero A).trans ((h 0).trans (z.MMN_zero A).symm)
  | succ _ ih =>
    exact (z.MMN_succ surj A).trans (Eq.trans (by rw [h,ih _ (fun i => h i.succ)])
      (z.MMN_succ surj' A).symm)

end Plates
end OAI.NumberTheory.RankCircuits.Square
