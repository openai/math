module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Code
public import OAI.NumberTheory.ShaFiniteness.Flags.Balanced

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}

/-- All-location-and-offset marker (expiry of no digit yet). -/
def locs (m : Word u n k) (step : Step n k) : u.Box × u.Γ := (m step).1

def digits (m : Word u n k) (j : Fin n) (i : Fin k) := (m (j,i)).2

namespace Code
variable (c : Code u k) (l : Layout u (Word u n k))

abbrev Pref (u : Param) (n k : ℕ) (j : Fin (n+1)) :=
  (Step n k → u.Box × u.Γ) × (Fin j.val → u.Γ)

/-- Prefix through j completed rounds. -/
def pref (j : Fin (n+1)) (m : Word u n k) : Pref u n k j :=
  (locs m, fun a => c.encode (digits m (a.castLE (Nat.le_of_lt_succ j.isLt))))

def fullEquiv : Word u n k ≃ Pref u n k (Fin.last n) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).trans <|
  Equiv.prodCongr (Equiv.refl _) <|
  (Equiv.curry ..).trans (Equiv.piCongrRight fun _ => c.encode)

theorem pref_last (m : Word u n k) : c.pref (Fin.last n) m = c.fullEquiv m := rfl


def split (u : Param) (k : ℕ) (j : Fin n) :
    Pref u n k j.succ ≃ Pref u n k j.castSucc × u.Γ :=
  (Equiv.prodCongr (Equiv.refl _) <|
    (Fin.snocEquiv (fun _ : Fin (j.val+1) => u.Γ)).symm.trans (Equiv.prodComm ..)).trans
    (Equiv.prodAssoc ..).symm

theorem split_pref (j : Fin n) (m : Word u n k) :
    split u k j (c.pref j.succ m) = (c.pref j.castSucc m, c.encode (digits m j)) := rfl

theorem pref_zero_iff (m m' : Word u n k) :
    c.pref 0 m = c.pref 0 m' ↔ locs m = locs m' :=
  ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (show (_ : Fin 0 → _) = _
    from funext fun i => Fin.elim0 i)⟩

def r (j : Fin (n+1)) := c.pref j ∘ l.mark

theorem dep_r (j) : DependsOn (c.r l j) l.mark.bits := l.mark.dep.map (c.pref j)

theorem balanced_r (j) : Balanced (c.r l j) := by
  induction j using Fin.reverseInduction with
  | last => exact l.mark.balanced.equiv c.fullEquiv
  | cast j ih => exact (ih.equiv (split u k j)).fst

/-- Endpoints and renewal readings. -/
def tRead (j) (w : TapeBits) := (c.r l j w, l.y w)

theorem balanced_t (j) : Balanced (c.tRead l j) :=
  (c.balanced_r l j).prod l.y.balanced (c.dep_r l j) l.y.dep
    (Finset.disjoint_coe.mpr l.disj.symm)


def minus (j : Fin n) (i : Fin (k+1)) (w : TapeBits) :=
  l.y w - c.partialSum i (digits (l.mark w) j)

def midRead (j : Fin n) (i) (w : TapeBits) := (c.r l j.castSucc w, c.minus l j i w)

theorem mid_zero (j) : c.midRead l j 0 = c.tRead l j.castSucc := by
  funext w
  simp [midRead, minus, tRead]

theorem balanced_mid (j i) : Balanced (c.midRead l j i) := by
  let g := l.shift (fun m => c.partialSum i (digits m j))
  have e : c.midRead l j i = fun w => c.tRead l j.castSucc (g w) := by
    funext w
    simp [midRead, minus, tRead, g, r]
  rw [e]
  exact (c.balanced_t l _).gate g

theorem balanced_minus (j i) : Balanced (c.minus l j i) :=
  (c.balanced_mid l j i).snd

private def redistribute (u : Param) (k : ℕ) (j : Fin n) :
    (Pref u n k j.succ × u.Γ) ≃ (Pref u n k j.castSucc × u.Γ) × u.Γ :=
  (Equiv.prodCongr (split u k j) (Equiv.refl _)).trans {
    toFun := fun ((p,b),y) => ((p,y-b),y)
    invFun := fun ((p,z),y) => ((p,y-z),y)
    left_inv := by simp [Function.LeftInverse]
    right_inv := by simp [Function.RightInverse, Function.LeftInverse]
  }


theorem renewal (j : Fin n) :
    ∃ e : (Pref u n k j.succ × u.Γ) ≃ (Pref u n k j.castSucc × u.Γ) × u.Γ,
    ∀ w, e (c.tRead l j.succ w) = (c.midRead l j (Fin.last k) w, l.y w) := by
  refine ⟨redistribute u k j, fun w => ?_⟩
  rw [midRead, minus, partialSum_last]
  rfl

theorem fixed_r (j i b g) (hg : g ∈ moves l c.τ (j,i) b) (w) :
    c.r l j.castSucc (g w) = c.r l j.castSucc w := by
  obtain ⟨f,rfl⟩ := hg
  simp [r]

theorem step_mid (j i b g) (hg : g ∈ moves l c.τ (j,i) b) (x y) :
    c.midRead l j (side i b) x = c.midRead l j (side i b) y ↔
      c.midRead l j i.castSucc (g x) = c.midRead l j i.castSucc (g y) := by
  simp_rw [midRead, c.fixed_r l j i b g hg, Prod.mk.injEq]
  apply and_congr_right
  intro h
  have e : locs (l.mark x) = locs (l.mark y) := congrArg Prod.fst h
  obtain ⟨f, rfl⟩ := hg

  have shift (w) :
      c.minus l j i.castSucc (l.shift (offset c.τ (j,i) b f) w) =
        c.minus l j (side i b) w - f (locs (l.mark w) (j,i)).1 := by
    cases b <;>
      simp [minus, offset, locs, partialSum_succ, digits] <;> abel
  rw [shift, shift, e, sub_left_inj]

end Code
end Assembly
end OAI.NumberTheory.ShaFiniteness
